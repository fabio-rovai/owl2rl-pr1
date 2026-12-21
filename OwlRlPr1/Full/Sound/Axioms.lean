import OwlRlPr1.Full.Sound.Graph

/-!
# RDF(O1) holds in the structure: axioms, annotations and the header

For each axiom of O1 that J satisfies, every triple of its translation
(Table 1, with the annotations of §2.3) holds in the structure under `β`;
so does the header. `graph_holds` assembles them: the whole of RDF(O1)
holds.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound

variable {c : Ctx}

open Dom

/-- What the proof uses about an axiom of O1. -/
structure AxFacts (c : Ctx) (ax : Axiom) : Prop where
  rl : ax.isRL = true
  wf : ax.wf = true
  anonOK : ax.anonOK = true
  uses : ∀ u ∈ ax.uses, u ∈ c.O.uses
  lits : ∀ lt ∈ ax.lits, lt ∈ c.O.lits
  anons : ∀ x ∈ ax.anons, c.keep (c.J.ind (.anon x))
  noAnn : ax.isAnnotationPropertyAxiom = false
  sat : c.J.sat ax

/-! ## Helpers -/

theorem distinct_map {α : Type} {l : List α} {f : α → E c} {R : E c → E c → Prop}
    (h : ∀ (i j : Nat) a b, i ≠ j → l[i]? = some a → l[j]? = some b → R (f a) (f b)) :
    Interp.DistinctPairs (l.map f) R := by
  intro i j a b hij ha hb
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  exact h i j a' b' hij ha' hb'

/-- The "consecutive pairs" rows hold when each pair of consecutive values does. -/
theorem GH_chainPairs {p : Node} :
    ∀ (ns : List Node), (∀ i a b, ns[i]? = some a → ns[i + 1]? = some b →
      Tm c (nv c a) (nv c p) (nv c b)) → GH c (chainPairs p ns)
  | [], _ => GH_nil
  | [_], _ => GH_nil
  | x :: y :: rest, h => by
    simp only [chainPairs]
    refine GH_cons (h 0 x y rfl rfl) (GH_chainPairs (y :: rest) fun i a b ha hb => h (i + 1) a b ?_ ?_)
    · simpa using ha
    · simpa using hb

theorem getElem?_of_map_nv {l : List (Node × Graph)} {vs : List (E c)} (h : Elts l vs) {i : Nat}
    {n : Node} (hn : (l.map Prod.fst)[i]? = some n) : vs[i]? = some (nv c n) := by
  have := map_fst_of h
  rw [← this, List.getElem?_map, hn]; rfl

theorem mapIdx_length {α : Type} (f : List Nat → α → Node × Graph) (q : List Nat) :
    ∀ (j : Nat) (l : List α), (mapIdx f q j l).length = l.length
  | _, [] => rfl
  | j, _ :: l => by simp [mapIdx, mapIdx_length f q (j + 1) l]

theorem disjointRDF_other {k : Nat} {p cl : Node} {es : List (Node × Graph)} (h : es.length ≠ 2) :
    disjointRDF k p cl es =
      { mains := [], side := ⟨.bnode (.gen [k]), R.rdfType, cl⟩ ::
          ⟨.bnode (.gen [k]), R.owl "members", (seqRDF [0, k] 0 es).1⟩ :: (seqRDF [0, k] 0 es).2,
        node := some (.bnode (.gen [k])) } := by
  unfold disjointRDF
  split
  · simp at h
  · rfl

theorem InO_of {CE : ClassExpr} (hu : ∀ u ∈ CE.uses, u ∈ c.O.uses) (hl : ∀ lt ∈ CE.lits, lt ∈ c.O.lits)
    (ha : CE.anons.isEmpty = true) : InO (c := c) CE :=
  ⟨hu, hl, List.isEmpty_iff.1 ha⟩

theorem InOL.of_mem {CEs : List ClassExpr} (h : InOL (c := c) CEs) {CE : ClassExpr} (hm : CE ∈ CEs) :
    InO (c := c) CE := by
  induction CEs with
  | nil => cases hm
  | cons CE' CEs ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.head
    · exact ih h.tail hm

theorem InOL_of {CEs : List ClassExpr} (hu : ∀ u ∈ ClassExpr.usesL CEs, u ∈ c.O.uses)
    (hl : ∀ lt ∈ ClassExpr.litsL CEs, lt ∈ c.O.lits) (ha : (ClassExpr.anonsL CEs).isEmpty = true) :
    InOL (c := c) CEs :=
  ⟨hu, hl, List.isEmpty_iff.1 ha⟩

/-- The class expression at child `i` of the axiom at `[k]`. -/
theorem ce_at {k i : Nat} {ax : Axiom} {CE : ClassExpr} (hl : locate c.O [k] = some (.ax ax))
    (hch : axChild ax i = some (.ce CE)) (hg : Good c CE) : Elt (CE.toRDF [i, k]) (valCE c CE) :=
  ce_rdf (by rw [locate_child hl]; exact hch) hg

theorem ope_at {k i : Nat} {ax : Axiom} {P : OPE} (hl : locate c.O [k] = some (.ax ax))
    (hch : axChild ax i = some (.ope P)) (hP : isObjProp c (valOPE c P)) :
    Elt (P.toRDF [i, k]) (valOPE c P) :=
  ope_rdf (by rw [locate_child hl]; exact hch) hP

theorem dr_at {k i : Nat} {ax : Axiom} {DR : DataRange} (hl : locate c.O [k] = some (.ax ax))
    (hch : axChild ax i = some (.dr DR)) (hg : GoodDR DR) : Elt (DR.toRDF [i, k]) (valDR c DR) :=
  dr_rdf (by rw [locate_child hl]; exact hch) hg

theorem args_ce {k : Nat} {ax : Axiom} {CEs : List ClassExpr} (hl : locate c.O [k] = some (.ax ax))
    (hch : axChild ax 0 = some (.ces CEs)) (hg : GoodAll c CEs) :
    Elts (args ClassExpr.toRDF k CEs) (CEs.map (valCE c)) := by
  have hl0 : locate c.O [0, k] = some (.ces CEs) := by rw [locate_child hl]; exact hch
  rw [args, ← ceL_eq]
  exact ceL_rdf [0, k] CEs 0 (fun i CE h => by
    rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h]) hg

theorem args_ope {k : Nat} {Ps : List OPE} (hl0 : locate c.O [0, k] = some (.opes Ps))
    (hP : ∀ P ∈ Ps, isObjProp c (valOPE c P)) : Elts (args OPE.toRDF k Ps) (Ps.map (valOPE c)) :=
  opeL_rdf [0, k] Ps 0 (fun i P h => by rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h]) hP

theorem nv_gen_ax {k : Nat} {ax : Axiom} (hl : locate c.O [k] = some (.ax ax)) :
    nv c (.bnode (.gen [k])) = axNode c ax := nv_gen hl

/-- Equivalence class expressions: `cx` is the Direct extension. -/
theorem equiv_iff (h : OHyp c) {CE : ClassExpr} (hs : CE.isEquiv = true) (hw : CE.wf = true)
    (hi : InO (c := c) CE) (x : E c) :
    typ c x (valCE c CE) ↔ ∃ o : Ob c, x = .obj o ∧ CE.ext c.J o.1 := by
  have hg := good_equiv h hs hw hi
  rw [typ_good hg]
  constructor
  · exact sub_ok hg (Or.inl (equiv_subsup hs).1)
  · rintro ⟨o, rfl, ho⟩; exact sup_ok hg (equiv_subsup hs).2 o ho

/-! ## Declarations and class axioms -/

theorem decl_rdf (h : OHyp c) {e : Entity} (hu : e.use ∈ c.O.uses) :
    Tm c (nv c e.toRDF.s) (nv c e.toRDF.p) (nv c e.toRDF.o) := by
  cases e with
  | datatype DT =>
    simp only [Entity.toRDF, R.rdfType, R.rdfsDatatype, nv_iri, valIRI_rdf, valIRI_rdfs, Tm_ent, pk_type]
    rw [typ_meta mk_datatype (by decide)]; trivial
  | cls C =>
    simp only [Entity.toRDF, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_cls (by decide)]
    have hg := cls_good h hu
    exact ⟨nonMeta_valCE (CE := .cls C) hg, fun y hy => good_obj hg ((ext1_good hg y).1 hy)⟩
  | objectProperty P =>
    simp only [Entity.toRDF, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_objProp (by decide)]
    exact ope_good (P := .op P) h hu
  | dataProperty P =>
    simp only [Entity.toRDF, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_dataProp (by decide)]
    exact dp_good h hu
  | annotationProperty P =>
    simp only [Entity.toRDF, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_annotationProperty (by decide)]; trivial
  | namedIndividual a =>
    simp only [Entity.toRDF, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_named (by decide)]
    obtain ⟨hk, he⟩ := ind_good h hu
    simp only [valInd] at he
    rw [he]
    exact c.J.named_ok a

theorem subClassOf_rdf (h : OHyp c) {k : Nat} {CE1 CE2 : ClassExpr}
    (hl : locate c.O [k] = some (.ax (.subClassOf CE1 CE2))) (hf : AxFacts c (.subClassOf CE1 CE2)) :
    GH c (((Axiom.subClassOf CE1 CE2).toRDF k).mains ++ ((Axiom.subClassOf CE1 CE2).toRDF k).side) := by
  have hrl := hf.rl; have hw := hf.wf; have ha := hf.anonOK
  simp only [Axiom.isRL, Bool.and_eq_true] at hrl
  simp only [Axiom.wf, Bool.and_eq_true] at hw
  simp only [Axiom.anonOK, Bool.and_eq_true] at ha
  have hi1 : InO (c := c) CE1 := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
    (fun lt hl => hf.lits lt (by simp [Axiom.lits, hl])) ha.1
  have hi2 : InO (c := c) CE2 := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
    (fun lt hl => hf.lits lt (by simp [Axiom.lits, hl])) ha.2
  have hg1 := good_sub h hrl.1 hw.1 hi1
  have hg2 := good_super h hrl.2 hw.2 hi2
  have e1 := ce_at (i := 0) hl rfl hg1
  have e2 := ce_at (i := 1) hl rfl hg2
  simp only [Axiom.toRDF]
  refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
  simp only [e1.1, e2.1, R.rdfsSubClassOf, nv_iri, valIRI_rdfs, Tm_ent, pk_sco]
  intro x hx
  obtain ⟨o, rfl, ho⟩ := sub_ok hg1 (Or.inl hrl.1) ((typ_good hg1 x).1 hx)
  exact (typ_good hg2 _).2 (sup_ok hg2 hrl.2 o (hf.sat o.1 ho))

theorem equivalentClasses_rdf (h : OHyp c) {k : Nat} {CEs : List ClassExpr}
    (hl : locate c.O [k] = some (.ax (.equivalentClasses CEs))) (hf : AxFacts c (.equivalentClasses CEs)) :
    GH c (((Axiom.equivalentClasses CEs).toRDF k).mains ++
      ((Axiom.equivalentClasses CEs).toRDF k).side) := by
  have hrl : ClassExpr.isEquivAll CEs = true := hf.rl
  have hw := hf.wf
  simp only [Axiom.wf, Bool.and_eq_true] at hw
  have hi : InOL (c := c) CEs := InOL_of (fun u hu => hf.uses u hu) (fun lt hl => hf.lits lt hl) hf.anonOK
  have hgo : ∀ CE ∈ CEs, InO (c := c) CE ∧ CE.isEquiv = true ∧ CE.wf = true := fun CE hCE =>
    ⟨hi.of_mem hCE, isEquivAll_iff.1 hrl CE hCE, wfAll_iff.1 hw.2 CE hCE⟩
  have hga : GoodAll c CEs := GoodAll_iff.2 fun CE hCE =>
    good_equiv h (hgo CE hCE).2.1 (hgo CE hCE).2.2 (hgo CE hCE).1
  have hes := args_ce hl rfl hga
  simp only [Axiom.toRDF]
  refine GH_append (GH_chainPairs _ fun i a b ha hb => ?_) (GH_triplesOf hes)
  have ha' := getElem?_of_map_nv hes ha
  have hb' := getElem?_of_map_nv hes hb
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha' hb'
  obtain ⟨CE, hCE, hCEa⟩ := ha'
  obtain ⟨CE', hCE', hCEb⟩ := hb'
  have hm := List.mem_of_getElem? hCE
  have hm' := List.mem_of_getElem? hCE'
  simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_eqc, ← hCEa, ← hCEb]
  intro x
  rw [equiv_iff h (hgo CE hm).2.1 (hgo CE hm).2.2 (hgo CE hm).1,
    equiv_iff h (hgo CE' hm').2.1 (hgo CE' hm').2.2 (hgo CE' hm').1]
  have hJ := hf.sat i (i + 1) CE CE' hCE hCE'
  exact ⟨fun ⟨o, ho, h1⟩ => ⟨o, ho, (hJ o.1).1 h1⟩, fun ⟨o, ho, h1⟩ => ⟨o, ho, (hJ o.1).2 h1⟩⟩

theorem disjointClasses_rdf (h : OHyp c) {k : Nat} {CEs : List ClassExpr}
    (hl : locate c.O [k] = some (.ax (.disjointClasses CEs))) (hf : AxFacts c (.disjointClasses CEs)) :
    GH c (((Axiom.disjointClasses CEs).toRDF k).mains ++
      ((Axiom.disjointClasses CEs).toRDF k).side) := by
  have hrl : ClassExpr.isSubAll CEs = true := hf.rl
  have hw := hf.wf
  simp only [Axiom.wf, Bool.and_eq_true] at hw
  have hi : InOL (c := c) CEs := InOL_of (fun u hu => hf.uses u hu) (fun lt hl => hf.lits lt hl) hf.anonOK
  have hgo : ∀ CE ∈ CEs, Good c CE := fun CE hCE =>
    good_sub h (isSubAll_iff.1 hrl CE hCE) (wfAll_iff.1 hw.2 CE hCE) (hi.of_mem hCE)
  have hga : GoodAll c CEs := GoodAll_iff.2 hgo
  have hes := args_ce hl rfl hga
  -- disjointness of positions i ≠ j, in the structure
  have hdis : ∀ (i j : Nat) CE CE', i ≠ j → CEs[i]? = some CE → CEs[j]? = some CE' →
      ∀ x, ¬ (cx c CE x ∧ cx c CE' x) := by
    intro i j CE CE' hij hCE hCE' x ⟨h1, h2⟩
    have hm := List.mem_of_getElem? hCE
    have hm' := List.mem_of_getElem? hCE'
    obtain ⟨o, rfl, ho⟩ := sub_ok (hgo CE hm) (Or.inl (isSubAll_iff.1 hrl CE hm)) h1
    obtain ⟨o', ho', ho''⟩ := sub_ok (hgo CE' hm') (Or.inl (isSubAll_iff.1 hrl CE' hm')) h2
    cases ho'
    exact hf.sat i j CE CE' hij hCE hCE' o.1 ⟨ho, ho''⟩
  simp only [Axiom.toRDF]
  by_cases h2 : CEs.length = 2
  · match CEs, h2, hes, hdis, hgo with
    | [CE1, CE2], _, hes, hdis, hgo =>
      simp only [args, mapIdx] at hes ⊢
      cases hes with
      | cons e1 hes' =>
        cases hes' with
        | cons e2 _ =>
          simp only [disjointRDF]
          refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
          simp only [e1.1, e2.1, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_dw]
          intro x ⟨h1, h2⟩
          exact hdis 0 1 CE1 CE2 (by decide) rfl rfl x
            ⟨(typ_good (hgo CE1 (by simp)) x).1 h1, (typ_good (hgo CE2 (by simp)) x).1 h2⟩
  · have hlen : (args ClassExpr.toRDF k CEs).length ≠ 2 := by rw [args, mapIdx_length]; exact h2
    rw [disjointRDF_other hlen]
    have hl0 : locate c.O [0, k] = some (.ces CEs) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 hes
    refine GH_append GH_nil (GH_cons ?_ (GH_cons ?_ hs.1))
    · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      rw [typ_meta mk_adc (by decide)]
      refine ⟨_, rfl, fun e he => ?_, distinct_map fun i j CE CE' hij hCE hCE' z hz => ?_⟩
      · simp only [List.mem_map] at he
        obtain ⟨CE, hCE, rfl⟩ := he
        exact nonMeta_valCE (hgo CE hCE)
      · rw [ext1_good (hgo CE (List.mem_of_getElem? hCE)), ext1_good (hgo CE' (List.mem_of_getElem? hCE'))] at hz
        exact hdis i j CE CE' hij hCE hCE' z hz
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_members, hs.2]
      exact ⟨_, rfl, rfl⟩

/-- The axioms handled by `objectPropertyAxiom_rdf`. -/
def _root_.OwlRlPr1.Full.Axiom.isObjectPropertyAxiom : Axiom → Bool
  | .subObjectPropertyOf .. | .subObjectPropertyChainOf .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .objectPropertyDomain ..
  | .objectPropertyRange .. | .functionalObjectProperty .. | .inverseFunctionalObjectProperty ..
  | .reflexiveObjectProperty .. | .irreflexiveObjectProperty .. | .symmetricObjectProperty ..
  | .asymmetricObjectProperty .. | .transitiveObjectProperty .. => true
  | _ => false

/-! ## Object property axioms -/

theorem ope_use {ax : Axiom} {P : OPE} (hf : AxFacts c ax) (hm : (P.name, Kind.objectProperty) ∈ ax.uses) :
    (P.name, Kind.objectProperty) ∈ c.O.uses := hf.uses _ hm

/-- A Direct inclusion of object properties gives the inclusion of their terms. -/
theorem ope_incl {P Q : OPE} (hP : isObjProp c (valOPE c P)) (hQ : isObjProp c (valOPE c Q))
    (hJ : ∀ x y, c.J.ope P x y → c.J.ope Q x y) (a b : E c) :
    pext c (valOPE c P) a b → pext c (valOPE c Q) a b := by
  intro hab
  obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP hab
  exact (ope_rel hQ x y).2 (hJ _ _ ((ope_rel hP x y).1 hab))

theorem ope_iff {P Q : OPE} (hP : isObjProp c (valOPE c P)) (hQ : isObjProp c (valOPE c Q))
    (hJ : ∀ x y, c.J.ope P x y ↔ c.J.ope Q x y) (a b : E c) :
    pext c (valOPE c P) a b ↔ pext c (valOPE c Q) a b :=
  ⟨ope_incl hP hQ (fun x y => (hJ x y).1) a b, ope_incl hQ hP (fun x y => (hJ x y).2) a b⟩

theorem chain_J {ch : List OPE} (hP : ∀ P ∈ ch, isObjProp c (valOPE c P)) :
    ∀ (x : Ob c) (b : E c), chainRel c (ch.map (valOPE c)) (.obj x) b →
      ∃ y : Ob c, b = .obj y ∧ c.J.chain ch x.1 y.1 := by
  induction ch with
  | nil => intro x b h; exact ⟨x, h.symm, rfl⟩
  | cons P ch ih =>
    intro x b ⟨m, hm, hr⟩
    have hP0 := hP P (by simp)
    obtain ⟨-, y, -, rfl⟩ := pext_obj hP0 hm
    obtain ⟨z, rfl, hz⟩ := ih (fun P' h => hP P' (by simp [h])) y b hr
    exact ⟨z, rfl, y.1, (ope_rel hP0 x y).1 hm, hz⟩

theorem opes_good (h : OHyp c) {ax : Axiom} {Ps : List OPE} (hf : AxFacts c ax)
    (hm : ∀ P ∈ Ps, (P.name, Kind.objectProperty) ∈ ax.uses) : ∀ P ∈ Ps, isObjProp c (valOPE c P) :=
  fun P hP => ope_good h (hf.uses _ (hm P hP))

theorem mem_flatMap_uses {Ps : List OPE} {P : OPE} (hP : P ∈ Ps) :
    (P.name, Kind.objectProperty) ∈ Ps.flatMap OPE.uses :=
  List.mem_flatMap.2 ⟨P, hP, by simp [OPE.uses]⟩

/-- An axiom with one main triple whose subject and object are property
expressions at `[0, k]` and `[1, k]`. -/
theorem two_ope_rdf {k : Nat} {ax : Axiom} {P1 P2 : OPE} {pr : Node}
    (hl : locate c.O [k] = some (.ax ax)) (h0 : axChild ax 0 = some (.ope P1))
    (h1 : axChild ax 1 = some (.ope P2)) (hP1 : isObjProp c (valOPE c P1))
    (hP2 : isObjProp c (valOPE c P2))
    (hT : Tm c (valOPE c P1) (nv c pr) (valOPE c P2)) :
    GH c ([⟨(P1.toRDF [0, k]).1, pr, (P2.toRDF [1, k]).1⟩] ++
      ((P1.toRDF [0, k]).2 ++ (P2.toRDF [1, k]).2)) := by
  have e1 := ope_at hl h0 hP1
  have e2 := ope_at hl h1 hP2
  refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
  simpa only [e1.1, e2.1] using hT

/-- A property characteristic: `T(OPE) rdf:type owl:...Property`. -/
theorem char_rdf {k : Nat} {ax : Axiom} {P : OPE} {cl : String} {m : MK}
    (hl : locate c.O [k] = some (.ax ax)) (h0 : axChild ax 0 = some (.ope P))
    (hP : isObjProp c (valOPE c P)) (hm : mk (.owl cl) = m) (hne : m ≠ .none)
    (hT : metaSem c m (valOPE c P)) :
    GH c ([⟨(P.toRDF [0, k]).1, R.rdfType, R.owl cl⟩] ++ (P.toRDF [0, k]).2) := by
  have e := ope_at hl h0 hP
  refine GH_append (GH_cons ?_ GH_nil) e.2
  simp only [e.1, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
  rw [typ_meta hm hne]; exact hT

theorem objectPropertyAxiom_rdf (h : OHyp c) {k : Nat} {ax : Axiom}
    (hl : locate c.O [k] = some (.ax ax)) (hf : AxFacts c ax)
    (hax : ax.isObjectPropertyAxiom = true) :
    GH c ((ax.toRDF k).mains ++ (ax.toRDF k).side) := by
  cases ax
  case subObjectPropertyOf P1 P2 =>
    have hP1 := ope_good (P := P1) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    have hP2 := ope_good (P := P2) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact two_ope_rdf hl rfl rfl hP1 hP2 (by
      simp only [R.rdfsSubPropertyOf, nv_iri, valIRI_rdfs, Tm_ent, pk_spo]
      exact ⟨Or.inl hP1, Or.inl hP2, ope_incl hP1 hP2 hf.sat⟩)
  case subObjectPropertyChainOf ch P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    have hch : ∀ P' ∈ ch, isObjProp c (valOPE c P') := fun P' hP' =>
      ope_good h (hf.uses _ (by simp only [Axiom.uses, List.mem_append]; exact Or.inl (mem_flatMap_uses hP')))
    have hw : 2 ≤ ch.length := by simpa [Axiom.wf] using hf.wf
    have hl0 : locate c.O [0, k] = some (.opes ch) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 (args_ope hl0 hch)
    have e := ope_at (i := 1) hl rfl hP
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) (GH_append e.2 hs.1)
    simp only [e.1, hs.2, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_pca, Sub.vals]
    refine ⟨Or.inl hP, _, rfl, fun e he => ?_, fun a b hab => ?_⟩
    · simp only [List.mem_map] at he; obtain ⟨P', hP', rfl⟩ := he; exact Or.inl (hch P' hP')
    · match ch, hch, hab, hw with
      | P0 :: ch', hch, hab, _ =>
        have hab' := hab
        obtain ⟨m, hm, -⟩ := hab'
        obtain ⟨x, -, rfl, -⟩ := pext_obj (hch P0 (by simp)) hm
        obtain ⟨y, rfl, hy⟩ := chain_J hch x b hab
        exact (ope_rel hP x y).2 (hf.sat _ _ hy)
  case equivalentObjectProperties Ps =>
    have hPs : ∀ P ∈ Ps, isObjProp c (valOPE c P) := fun P hP =>
      ope_good h (hf.uses _ (by simp only [Axiom.uses]; exact mem_flatMap_uses hP))
    have hl0 : locate c.O [0, k] = some (.opes Ps) := by rw [locate_child hl]; rfl
    have hes := args_ope hl0 hPs
    simp only [Axiom.toRDF]
    refine GH_append (GH_chainPairs _ fun i a b ha hb => ?_) (GH_triplesOf hes)
    have ha' := getElem?_of_map_nv hes ha
    have hb' := getElem?_of_map_nv hes hb
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha' hb'
    obtain ⟨P, hP, hPa⟩ := ha'
    obtain ⟨Q, hQ, hQb⟩ := hb'
    have h1 := hPs P (List.mem_of_getElem? hP)
    have h2 := hPs Q (List.mem_of_getElem? hQ)
    simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_eqp, ← hPa, ← hQb]
    exact ⟨Or.inl h1, Or.inl h2, ope_iff h1 h2 (hf.sat i (i + 1) P Q hP hQ)⟩
  case disjointObjectProperties Ps =>
    have hPs : ∀ P ∈ Ps, isObjProp c (valOPE c P) := fun P hP =>
      ope_good h (hf.uses _ (by simp only [Axiom.uses]; exact mem_flatMap_uses hP))
    have hl0 : locate c.O [0, k] = some (.opes Ps) := by rw [locate_child hl]; rfl
    have hes := args_ope hl0 hPs
    have hdis : ∀ (i j : Nat) P Q, i ≠ j → Ps[i]? = some P → Ps[j]? = some Q →
        ∀ a b, ¬ (pext c (valOPE c P) a b ∧ pext c (valOPE c Q) a b) := by
      intro i j P Q hij hP hQ a b ⟨h1, h2⟩
      have hp := hPs P (List.mem_of_getElem? hP)
      have hq := hPs Q (List.mem_of_getElem? hQ)
      obtain ⟨x, y, rfl, rfl⟩ := pext_obj hp h1
      exact hf.sat i j P Q hij hP hQ x.1 y.1 ⟨(ope_rel hp x y).1 h1, (ope_rel hq x y).1 h2⟩
    simp only [Axiom.toRDF]
    by_cases h2 : Ps.length = 2
    · match Ps, h2, hes, hdis, hPs with
      | [P1, P2], _, hes, hdis, hPs =>
        simp only [args, mapIdx] at hes ⊢
        cases hes with
        | cons e1 hes' =>
          cases hes' with
          | cons e2 _ =>
            simp only [disjointRDF]
            refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
            simp only [e1.1, e2.1, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_pdw]
            exact ⟨Or.inl (hPs P1 (by simp)), Or.inl (hPs P2 (by simp)),
              hdis 0 1 P1 P2 (by decide) rfl rfl⟩
    · have hlen : (args OPE.toRDF k Ps).length ≠ 2 := by rw [args, mapIdx_length]; exact h2
      rw [disjointRDF_other hlen]
      have hs := seq_at hl0 hes
      refine GH_append GH_nil (GH_cons ?_ (GH_cons ?_ hs.1))
      · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
        rw [typ_meta mk_adp (by decide)]
        refine ⟨_, rfl, fun e he => ?_, distinct_map fun i j P Q hij hP hQ => hdis i j P Q hij hP hQ⟩
        simp only [List.mem_map] at he
        obtain ⟨P, hP, rfl⟩ := he
        exact Or.inl (hPs P hP)
      · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_members, hs.2]
        exact ⟨_, rfl, rfl⟩
  case inverseObjectProperties P1 P2 =>
    have hP1 := ope_good (P := P1) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    have hP2 := ope_good (P := P2) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact two_ope_rdf hl rfl rfl hP1 hP2 (by
      simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_inv]
      refine ⟨Or.inl hP1, Or.inl hP2, fun a b => ⟨fun hab => ?_, fun hab => ?_⟩⟩
      · obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP1 hab
        exact (ope_rel hP2 y x).2 ((hf.sat _ _).1 ((ope_rel hP1 x y).1 hab))
      · obtain ⟨y, x, rfl, rfl⟩ := pext_obj hP2 hab
        exact (ope_rel hP1 x y).2 ((hf.sat _ _).2 ((ope_rel hP2 y x).1 hab)))
  case objectPropertyDomain P CE =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    have hs : CE.isSuper = true := hf.rl
    have hw : CE.wf = true := hf.wf
    have hi : InO (c := c) CE := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
      (fun lt hl => hf.lits lt hl) hf.anonOK
    have hg := good_super h hs hw hi
    have e1 := ope_at (i := 0) hl rfl hP
    have e2 := ce_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
    simp only [e1.1, e2.1, R.rdfsDomain, nv_iri, valIRI_rdfs, Tm_ent, pk_dom]
    refine ⟨Or.inl hP, fun a b hab => ?_⟩
    obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP hab
    exact (typ_good hg _).2 (sup_ok hg hs x (hf.sat _ _ ((ope_rel hP x y).1 hab)))
  case objectPropertyRange P CE =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    have hs : CE.isSuper = true := hf.rl
    have hw : CE.wf = true := hf.wf
    have hi : InO (c := c) CE := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
      (fun lt hl => hf.lits lt hl) hf.anonOK
    have hg := good_super h hs hw hi
    have e1 := ope_at (i := 0) hl rfl hP
    have e2 := ce_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 e2.2)
    simp only [e1.1, e2.1, R.rdfsRange, nv_iri, valIRI_rdfs, Tm_ent, pk_rng]
    refine ⟨Or.inl hP, fun a b hab => ?_⟩
    obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP hab
    exact (typ_good hg _).2 (sup_ok hg hs y (hf.sat _ _ ((ope_rel hP x y).1 hab)))
  case functionalObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_fp (by decide) ⟨Or.inl hP, fun a b₁ b₂ h1 h2 => by
      obtain ⟨x, y₁, rfl, rfl⟩ := pext_obj hP h1
      obtain ⟨-, y₂, -, rfl⟩ := pext_obj hP h2
      rw [Subtype.ext (hf.sat _ _ _ ((ope_rel hP x y₁).1 h1) ((ope_rel hP x y₂).1 h2))]⟩
  case inverseFunctionalObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_ifp (by decide) ⟨Or.inl hP, fun a₁ a₂ b h1 h2 => by
      obtain ⟨x₁, y, rfl, rfl⟩ := pext_obj hP h1
      obtain ⟨x₂, -, rfl, -⟩ := pext_obj hP h2
      rw [Subtype.ext (hf.sat _ _ _ ((ope_rel hP x₁ y).1 h1) ((ope_rel hP x₂ y).1 h2))]⟩
  case irreflexiveObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_irp (by decide) ⟨Or.inl hP, fun a h1 => by
      obtain ⟨x, -, rfl, -⟩ := pext_obj hP h1
      exact hf.sat _ ((ope_rel hP x x).1 h1)⟩
  case symmetricObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_symp (by decide) ⟨Or.inl hP, fun a b h1 => by
      obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP h1
      exact (ope_rel hP y x).2 (hf.sat _ _ ((ope_rel hP x y).1 h1))⟩
  case asymmetricObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_asyp (by decide) ⟨Or.inl hP, fun a b h1 h2 => by
      obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP h1
      exact hf.sat _ _ ((ope_rel hP x y).1 h1) ((ope_rel hP y x).1 h2)⟩
  case transitiveObjectProperty P =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    exact char_rdf hl rfl hP mk_trp (by decide) ⟨Or.inl hP, fun a b d h1 h2 => by
      obtain ⟨x, y, rfl, rfl⟩ := pext_obj hP h1
      obtain ⟨-, z, -, rfl⟩ := pext_obj hP h2
      exact (ope_rel hP x z).2 (hf.sat _ _ _ ((ope_rel hP x y).1 h1) ((ope_rel hP y z).1 h2))⟩
  case reflexiveObjectProperty P => exact absurd hf.rl (by simp [Axiom.isRL])
  all_goals simp [Axiom.isObjectPropertyAxiom] at hax

/-! ## Data property axioms, keys and assertions -/

theorem dp_incl {P Q : IRI} (hP : isDataProp c (valIRI c P)) (hQ : isDataProp c (valIRI c Q))
    (hJ : ∀ x y, c.J.dp P x y → c.J.dp Q x y) (a b : E c) :
    pext c (valIRI c P) a b → pext c (valIRI c Q) a b := by
  intro hab
  obtain ⟨x, d, rfl, rfl⟩ := pext_data hP hab
  exact (dp_rel hQ x d).2 (hJ _ _ ((dp_rel hP x d).1 hab))

theorem dp_iff {P Q : IRI} (hP : isDataProp c (valIRI c P)) (hQ : isDataProp c (valIRI c Q))
    (hJ : ∀ x y, c.J.dp P x y ↔ c.J.dp Q x y) (a b : E c) :
    pext c (valIRI c P) a b ↔ pext c (valIRI c Q) a b :=
  ⟨dp_incl hP hQ (fun x y => (hJ x y).1) a b, dp_incl hQ hP (fun x y => (hJ x y).2) a b⟩

theorem ind_ok (h : OHyp c) {ax : Axiom} (hf : AxFacts c ax) {a : Individual}
    (hu : ∀ u ∈ a.uses, u ∈ ax.uses) (han : ∀ x ∈ a.anons, x ∈ ax.anons) : IndOK c a := by
  cases a with
  | named i => exact ind_good h (hf.uses _ (hu _ (by simp [Individual.uses])))
  | anon x =>
    have hk := hf.anons x (han x (by simp [Individual.anons]))
    exact ⟨hk, by simp [valInd, hk]⟩

theorem pk_builtin_ap : ∀ AP ∈ builtinAnnotationProperties, pk AP = .free ∧ AP.isReserved = true := by
  decide

/-- An annotation property of O is true of everything. -/
theorem ap_free (h : OHyp c) {AP : IRI} (hu : (AP, Kind.annotationProperty) ∈ c.O.uses) (s o : E c) :
    Tm c s (valIRI c AP) o := by
  cases hr : AP.isReserved
  · rw [valIRI_of_use hu (by decide)]
    cases AP with
    | user str =>
      rw [Tm_ent, pk_user]
      simp only [pextI]
      rw [if_neg (fun ho => absurd (h.pun.unique hu ho) (by decide)),
        if_neg (fun hd => absurd (h.pun.unique hu hd) (by decide))]
      trivial
    | _ => simp [IRI.isReserved] at hr
  · obtain ⟨hp, -⟩ := pk_builtin_ap AP (builtin_ap (h.res _ hu hr))
    rw [valIRI_res hr]; exact Tm_free hp s o

theorem dps_good (h : OHyp c) {ax : Axiom} {Ps : List IRI} (hf : AxFacts c ax)
    (hm : ∀ P ∈ Ps, (P, Kind.dataProperty) ∈ ax.uses) : ∀ P ∈ Ps, isDataProp c (valIRI c P) :=
  fun P hP => dp_good h (hf.uses _ (hm P hP))

theorem mem_dpUses {Ps : List IRI} {P : IRI} (hP : P ∈ Ps) : (P, Kind.dataProperty) ∈ dpUses Ps :=
  List.mem_map.2 ⟨P, hP, rfl⟩

theorem map_dt_ok : ∀ DT ∈ owl2DatatypeMapIRIs, DT ≠ V.owlThing ∧ DT ≠ V.owlNothing ∧ mk DT = .none := by
  decide

theorem dt_typ (h : OHyp c) {DT : IRI} (hu : (DT, Kind.datatype) ∈ c.O.uses) (x : E c) :
    typ c x (valIRI c DT) ↔ ∃ d, x = .dat d ∧ c.J.dt DT d := by
  rw [valIRI_of_use hu (by decide)]
  have hres : DT.isReserved = true → DT ≠ V.owlThing ∧ DT ≠ V.owlNothing ∧ mk DT = .none := by
    intro hr
    rcases builtin_dt (h.res _ hu hr) with rfl | h1
    · exact ⟨by decide, by decide, rfl⟩
    · exact map_dt_ok DT h1
  have hT : DT ≠ V.owlThing := by
    cases hr : DT.isReserved
    · rintro rfl; cases hr
    · exact (hres hr).1
  have hN : DT ≠ V.owlNothing := by
    cases hr : DT.isReserved
    · rintro rfl; cases hr
    · exact (hres hr).2.1
  have hm : mk DT = .none := by
    cases hr : DT.isReserved
    · cases DT <;> simp_all [IRI.isReserved]
    · exact (hres hr).2.2
  rw [typ_none hm]
  cases x with
  | obj o =>
    simp only [cext1Ent]
    refine ⟨fun ⟨h1, _⟩ => ?_, fun ⟨d, hd, _⟩ => by cases hd⟩
    rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd h1 hT
    · exact absurd (h.pun.unique hu h1) (by decide)
  | dat d =>
    simp only [cext1Ent]
    exact ⟨fun ⟨_, _, _, h1⟩ => ⟨d, rfl, h1⟩, fun ⟨d', hd, h1⟩ => by
      cases hd; exact ⟨hT, hN, Or.inr hu, h1⟩⟩
  | _ => simp [cext1Ent]

theorem otherAxiom_rdf (h : OHyp c) {k : Nat} {ax : Axiom}
    (hl : locate c.O [k] = some (.ax ax)) (hf : AxFacts c ax) :
    GH c ((ax.toRDF k).mains ++ (ax.toRDF k).side) := by
  cases ax
  case declaration e =>
    exact GH_append (GH_cons (decl_rdf h (hf.uses _ (by simp [Axiom.uses]))) GH_nil) GH_nil
  case subClassOf CE1 CE2 => exact subClassOf_rdf h hl hf
  case equivalentClasses CEs => exact equivalentClasses_rdf h hl hf
  case disjointClasses CEs => exact disjointClasses_rdf h hl hf
  case disjointUnion => exact absurd hf.rl (by simp [Axiom.isRL])
  case subDataPropertyOf P1 P2 =>
    have hP1 := dp_good (P := P1) h (hf.uses _ (by simp [Axiom.uses, dpUses]))
    have hP2 := dp_good (P := P2) h (hf.uses _ (by simp [Axiom.uses, dpUses]))
    refine GH_append (GH_cons ?_ GH_nil) GH_nil
    simp only [R.rdfsSubPropertyOf, nv_iri, valIRI_rdfs, Tm_ent, pk_spo]
    exact ⟨Or.inr hP1, Or.inr hP2, dp_incl hP1 hP2 hf.sat⟩
  case equivalentDataProperties Ps =>
    have hPs := dps_good h hf (fun P hP => by simp only [Axiom.uses]; exact mem_dpUses hP)
    refine GH_append (GH_chainPairs _ fun i a b ha hb => ?_) GH_nil
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨P, hP, rfl⟩ := ha
    obtain ⟨Q, hQ, rfl⟩ := hb
    have h1 := hPs P (List.mem_of_getElem? hP)
    have h2 := hPs Q (List.mem_of_getElem? hQ)
    simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_eqp]
    exact ⟨Or.inr h1, Or.inr h2, dp_iff h1 h2 (hf.sat i (i + 1) P Q hP hQ)⟩
  case disjointDataProperties Ps =>
    have hPs := dps_good h hf (fun P hP => by simp only [Axiom.uses]; exact mem_dpUses hP)
    have hdis : ∀ (i j : Nat) P Q, i ≠ j → Ps[i]? = some P → Ps[j]? = some Q →
        ∀ a b, ¬ (pext c (valIRI c P) a b ∧ pext c (valIRI c Q) a b) := by
      intro i j P Q hij hP hQ a b ⟨h1, h2⟩
      have hp := hPs P (List.mem_of_getElem? hP)
      have hq := hPs Q (List.mem_of_getElem? hQ)
      obtain ⟨x, d, rfl, rfl⟩ := pext_data hp h1
      exact hf.sat i j P Q hij hP hQ x.1 d ⟨(dp_rel hp x d).1 h1, (dp_rel hq x d).1 h2⟩
    have hes := iris_elts (c := c) Ps
    simp only [Axiom.toRDF]
    by_cases h2 : Ps.length = 2
    · match Ps, h2, hdis, hPs with
      | [P1, P2], _, hdis, hPs =>
        simp only [List.map, disjointRDF]
        refine GH_append (GH_cons ?_ GH_nil) (GH_append GH_nil GH_nil)
        simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_pdw]
        exact ⟨Or.inr (hPs P1 (by simp)), Or.inr (hPs P2 (by simp)), hdis 0 1 P1 P2 (by decide) rfl rfl⟩
    · have hlen : (Ps.map fun P => (Node.iri P, ([] : Graph))).length ≠ 2 := by simpa using h2
      rw [disjointRDF_other hlen]
      have hl0 : locate c.O [0, k] = some (.dps Ps) := by rw [locate_child hl]; rfl
      have hs := seq_at hl0 hes
      refine GH_append GH_nil (GH_cons ?_ (GH_cons ?_ hs.1))
      · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
        rw [typ_meta mk_adp (by decide)]
        refine ⟨_, rfl, fun e he => ?_, distinct_map fun i j P Q hij hP hQ => hdis i j P Q hij hP hQ⟩
        simp only [List.mem_map] at he
        obtain ⟨P, hP, rfl⟩ := he
        exact Or.inr (hPs P hP)
      · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_members, hs.2]
        exact ⟨_, rfl, rfl⟩
  case dataPropertyDomain P CE =>
    have hP := dp_good (P := P) h (hf.uses _ (by simp [Axiom.uses]))
    have hs : CE.isSuper = true := hf.rl
    have hw : CE.wf = true := hf.wf
    have hi : InO (c := c) CE := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
      (fun lt hl => hf.lits lt hl) hf.anonOK
    have hg := good_super h hs hw hi
    have e2 := ce_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) e2.2
    simp only [e2.1, R.rdfsDomain, nv_iri, valIRI_rdfs, Tm_ent, pk_dom]
    refine ⟨Or.inr hP, fun a b hab => ?_⟩
    obtain ⟨x, d, rfl, rfl⟩ := pext_data hP hab
    exact (typ_good hg _).2 (sup_ok hg hs x (hf.sat _ _ ((dp_rel hP x d).1 hab)))
  case dataPropertyRange P DR =>
    have hP := dp_good (P := P) h (hf.uses _ (by simp [Axiom.uses]))
    have hs : DR.isRL = true := hf.rl
    have hw := hf.wf
    simp only [Axiom.wf, Bool.and_eq_true] at hw
    have hg := dr_good hs hw.2
    have e2 := dr_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) e2.2
    simp only [e2.1, R.rdfsRange, nv_iri, valIRI_rdfs, Tm_ent, pk_rng]
    refine ⟨Or.inr hP, fun a b hab => ?_⟩
    obtain ⟨x, d, rfl, rfl⟩ := pext_data hP hab
    exact (typ_goodDR hg _).2 ((dx_iff hg d).2 (hf.sat _ _ ((dp_rel hP x d).1 hab)))
  case functionalDataProperty P =>
    have hP := dp_good (P := P) h (hf.uses _ (by simp [Axiom.uses]))
    refine GH_append (GH_cons ?_ GH_nil) GH_nil
    simp only [R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_fp (by decide)]
    refine ⟨Or.inr hP, fun a b₁ b₂ h1 h2 => ?_⟩
    obtain ⟨x, d₁, rfl, rfl⟩ := pext_data hP h1
    obtain ⟨-, d₂, -, rfl⟩ := pext_data hP h2
    rw [hf.sat _ _ _ ((dp_rel hP x d₁).1 h1) ((dp_rel hP x d₂).1 h2)]
  case datatypeDefinition DT DR =>
    have hs : DR.isRL = true := hf.rl
    have hw := hf.wf
    simp only [Axiom.wf, Bool.and_eq_true] at hw
    have hg := dr_good hs hw.2
    have e2 := dr_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) e2.2
    simp only [e2.1, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_eqc]
    intro x
    rw [dt_typ h (hf.uses _ (by simp [Axiom.uses])), typ_goodDR hg]
    constructor
    · rintro ⟨d, rfl, hd⟩
      exact (dx_iff hg d).2 ((hf.sat [d]).1 ⟨d, rfl, hd⟩)
    · intro hx
      obtain ⟨d, rfl⟩ : ∃ d, x = .dat d := by
        have := dx_dat hg hx; cases x <;> simp_all [isDat]
      obtain ⟨y, hy, hdt⟩ := (hf.sat [d]).2 ((dx_iff hg d).1 hx)
      simp only [List.cons.injEq, and_true] at hy
      exact ⟨d, rfl, hy ▸ hdt⟩
  case hasKey CE ops dps =>
    have hs : CE.isSub = true := hf.rl
    have hw := hf.wf
    simp only [Axiom.wf, Bool.and_eq_true] at hw
    have hi : InO (c := c) CE := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
      (fun lt hl => hf.lits lt hl) hf.anonOK
    have hg := good_sub h hs hw.1.1.1 hi
    have hops : ∀ P ∈ ops, isObjProp c (valOPE c P) := fun P hP =>
      ope_good h (hf.uses _ (by
        simp only [Axiom.uses, List.mem_append]; exact Or.inl (Or.inr (mem_flatMap_uses hP))))
    have hdps := dps_good h hf (fun P hP => by
      simp only [Axiom.uses, List.mem_append]; exact Or.inr (mem_dpUses hP))
    have hl0 : locate c.O [0, k] = some (.key ops dps) := by rw [locate_child hl]; rfl
    have hes : Elts (args OPE.toRDF k ops ++ dps.map fun P => (Node.iri P, ([] : Graph)))
        ((Sub.key ops dps).vals c) :=
      (opeL_rdf [0, k] ops 0 (fun i P h => by rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h])
        hops).append (iris_elts dps)
    have hseq := seq_at hl0 hes
    have e1 := ce_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) (GH_append e1.2 hseq.1)
    simp only [e1.1, hseq.2, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_key]
    refine ⟨_, rfl, fun e he => ?_, fun x y hx hy htx hty hk => ?_⟩
    · simp only [Sub.vals, List.mem_append, List.mem_map] at he
      rcases he with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
      · exact Or.inl (hops P hP)
      · exact Or.inr (hdps P hP)
    · obtain ⟨a, rfl, ha⟩ := sub_ok hg (Or.inl hs) ((typ_good hg _).1 htx)
      obtain ⟨b, rfl, hb⟩ := sub_ok hg (Or.inl hs) ((typ_good hg _).1 hty)
      congr 1
      apply Subtype.ext
      refine hf.sat a.1 b.1 ha hx hb hy (fun P hP => ?_) (fun P hP => ?_)
      · obtain ⟨z, h1, h2, h3⟩ := hk (valOPE c P) (by simp only [Sub.vals, List.mem_append, List.mem_map]; exact Or.inl ⟨P, hP, rfl⟩)
        have hp := hops P hP
        obtain ⟨-, z', -, rfl⟩ := pext_obj hp h1
        exact ⟨z'.1, (ope_rel hp a z').1 h1, (ope_rel hp b z').1 h2, h3 hp⟩
      · obtain ⟨z, h1, h2, -⟩ := hk (valIRI c P) (by simp only [Sub.vals, List.mem_append, List.mem_map]; exact Or.inr ⟨P, hP, rfl⟩)
        have hp := hdps P hP
        obtain ⟨-, d, -, rfl⟩ := pext_data hp h1
        exact ⟨d, (dp_rel hp a d).1 h1, (dp_rel hp b d).1 h2⟩
  case sameIndividual as =>
    have hok : ∀ a ∈ as, IndOK c a := fun a ha => ind_ok h hf
      (fun u hu => by simp only [Axiom.uses, List.mem_flatMap]; exact ⟨a, ha, hu⟩)
      (fun x hx => by simp only [Axiom.anons, List.mem_flatMap]; exact ⟨a, ha, hx⟩)
    refine GH_append (GH_chainPairs _ fun i n m hn hm => ?_) GH_nil
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hn hm
    obtain ⟨a, ha, rfl⟩ := hn
    obtain ⟨b, hb, rfl⟩ := hm
    obtain ⟨hka, hva⟩ := hok a (List.mem_of_getElem? ha)
    obtain ⟨hkb, hvb⟩ := hok b (List.mem_of_getElem? hb)
    simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_same, nv_ind, hva, hvb]
    congr 1; apply Subtype.ext
    exact hf.sat i (i + 1) a b ha hb
  case differentIndividuals as =>
    have hok : ∀ a ∈ as, IndOK c a := fun a ha => ind_ok h hf
      (fun u hu => by simp only [Axiom.uses, List.mem_flatMap]; exact ⟨a, ha, hu⟩)
      (fun x hx => by simp only [Axiom.anons, List.mem_flatMap]; exact ⟨a, ha, hx⟩)
    have hdis : ∀ (i j : Nat) a b, i ≠ j → as[i]? = some a → as[j]? = some b → valInd c a ≠ valInd c b := by
      intro i j a b hij ha hb he
      obtain ⟨hka, hva⟩ := hok a (List.mem_of_getElem? ha)
      obtain ⟨hkb, hvb⟩ := hok b (List.mem_of_getElem? hb)
      rw [hva, hvb] at he
      simp only [Dom.obj.injEq, Subtype.mk.injEq] at he
      exact hf.sat i j a b hij ha hb he
    have hes := inds_elts (c := c) as
    simp only [Axiom.toRDF]
    by_cases h2 : as.length = 2
    · match as, h2, hdis with
      | [a1, a2], _, hdis =>
        simp only [List.map, disjointRDF]
        refine GH_append (GH_cons ?_ GH_nil) (GH_append GH_nil GH_nil)
        simp only [R.owl, nv_iri, valIRI_owl, Tm_ent, pk_diff, nv_ind]
        exact hdis 0 1 a1 a2 (by decide) rfl rfl
    · have hlen : (as.map fun a => (a.node, ([] : Graph))).length ≠ 2 := by simpa using h2
      rw [disjointRDF_other hlen]
      have hl0 : locate c.O [0, k] = some (.inds as) := by rw [locate_child hl]; rfl
      have hs := seq_at hl0 hes
      refine GH_append GH_nil (GH_cons ?_ (GH_cons ?_ hs.1))
      · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
        rw [typ_meta mk_allDiff (by decide)]
        exact ⟨_, rfl, distinct_map hdis⟩
      · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_members, hs.2]
        exact ⟨_, rfl, rfl⟩
  case classAssertion CE a =>
    have hs : CE.isSuper = true := hf.rl
    have hw : CE.wf = true := hf.wf
    have ha := hf.anonOK
    simp only [Axiom.anonOK] at ha
    have hi : InO (c := c) CE := InO_of (fun u hu => hf.uses u (by simp [Axiom.uses, hu]))
      (fun lt hl => hf.lits lt (by simp [Axiom.lits, hl])) ha
    have hg := good_super h hs hw hi
    obtain ⟨hk, hv⟩ := ind_ok h hf (a := a) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    have e1 := ce_at (i := 1) hl rfl hg
    simp only [Axiom.toRDF]
    refine GH_append (GH_cons ?_ GH_nil) e1.2
    simp only [e1.1, R.rdfType, nv_iri, valIRI_rdf, Tm_ent, pk_type, nv_ind, hv]
    exact (typ_good hg _).2 (sup_ok hg hs ⟨_, hk⟩ hf.sat)
  case objectPropertyAssertion P a1 a2 =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    obtain ⟨hk1, hv1⟩ := ind_ok h hf (a := a1) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    obtain ⟨hk2, hv2⟩ := ind_ok h hf (a := a2) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    have hJ := (ope_rel hP ⟨_, hk1⟩ ⟨_, hk2⟩).2 hf.sat
    cases P with
    | op P =>
      refine GH_append (GH_cons ?_ GH_nil) GH_nil
      simp only [nv_ind, nv_iri, hv1, hv2]
      exact (Tm_prop (Or.inl hP) _ _).2 hJ
    | inv P =>
      refine GH_append (GH_cons ?_ GH_nil) GH_nil
      have hP' : isObjPropI c P := hP
      simp only [nv_ind, nv_iri, hv1, hv2, valIRI_of_objPropI hP']
      simp only [valOPE, pext, hP', true_and] at hJ
      exact (Tm_prop (p := .ent P) (Or.inl hP') _ _).2 hJ
  case negativeObjectPropertyAssertion P a1 a2 =>
    have hP := ope_good (P := P) h (hf.uses _ (by simp [Axiom.uses, OPE.uses]))
    obtain ⟨hk1, hv1⟩ := ind_ok h hf (a := a1) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    obtain ⟨hk2, hv2⟩ := ind_ok h hf (a := a2) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    have e := ope_at (i := 0) hl rfl hP
    simp only [Axiom.toRDF, List.nil_append]
    refine GH_cons ?_ (GH_cons ?_ (GH_cons ?_ (GH_cons ?_ e.2)))
    · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      rw [typ_meta mk_npa (by decide)]; trivial
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_src, nv_ind]
      exact ⟨_, _, _, rfl, rfl⟩
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_aprop, e.1]
      refine ⟨_, _, _, rfl, rfl, Or.inl hP, ?_⟩
      rw [hv1, hv2, ope_rel hP]; exact hf.sat
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_tgtI, nv_ind]
      exact ⟨_, _, _, rfl, rfl⟩
  case dataPropertyAssertion P a lt =>
    have hP := dp_good (P := P) h (hf.uses _ (by simp [Axiom.uses]))
    obtain ⟨hk, hv⟩ := ind_ok h hf (a := a) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    obtain ⟨v, hlv⟩ := Option.isSome_iff_exists.1 (h.vlt lt (hf.lits lt (by simp [Axiom.lits])))
    refine GH_append (GH_cons ?_ GH_nil) GH_nil
    simp only [nv_ind, nv_iri, Literal.node, nv_lit, hv, litVal_of_value hlv]
    exact (Tm_prop (Or.inr hP) _ _).2 ((dp_rel hP ⟨_, hk⟩ _).2 hf.sat)
  case negativeDataPropertyAssertion P a lt =>
    have hP := dp_good (P := P) h (hf.uses _ (by simp [Axiom.uses]))
    obtain ⟨hk, hv⟩ := ind_ok h hf (a := a) (fun u hu => by simp [Axiom.uses, hu])
      (fun x hx => by simp [Axiom.anons, hx])
    obtain ⟨v, hlv⟩ := Option.isSome_iff_exists.1 (h.vlt lt (hf.lits lt (by simp [Axiom.lits])))
    simp only [Axiom.toRDF, List.nil_append]
    refine GH_cons ?_ (GH_cons ?_ (GH_cons ?_ (GH_cons ?_ GH_nil)))
    · simp only [nv_gen_ax hl, axNode, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      rw [typ_meta mk_npa (by decide)]; trivial
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_src, nv_ind]
      exact ⟨_, _, _, rfl, rfl⟩
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_aprop]
      refine ⟨_, _, _, rfl, rfl, Or.inr hP, ?_⟩
      rw [hv, litVal_of_value hlv, dp_rel hP]; exact hf.sat
    · simp only [nv_gen_ax hl, axNode, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_tgtV, Literal.node, nv_lit]
      exact ⟨_, _, _, rfl, rfl⟩
  case annotationAssertion AP s v =>
    exact GH_append (GH_cons (ap_free h (hf.uses _ (by simp [Axiom.uses])) _ _) GH_nil) GH_nil
  case subAnnotationPropertyOf | annotationPropertyDomain | annotationPropertyRange =>
    exact absurd hf.noAnn (by simp [Axiom.isAnnotationPropertyAxiom])
  all_goals exact objectPropertyAxiom_rdf h hl hf rfl

/-! ## Annotations, the header, and the whole graph -/

@[simp] theorem pk_annotatedSource : pk (.owl "annotatedSource") = .free := rfl
@[simp] theorem pk_annotatedProperty : pk (.owl "annotatedProperty") = .free := rfl
@[simp] theorem pk_annotatedTarget : pk (.owl "annotatedTarget") = .free := rfl
@[simp] theorem pk_versionIRI : pk (.owl "versionIRI") = .free := rfl
@[simp] theorem pk_imports : pk (.owl "imports") = .free := rfl

theorem free_owl {s : String} (hp : pk (.owl s) = .free) (a b : Node) :
    Tm c (nv c a) (nv c (R.owl s)) (nv c b) := by
  simp only [R.owl, nv_iri, valIRI_owl]; exact Tm_free hp _ _

theorem type_top {s : String} (hm : mk (.owl s) = .top) (a : Node) :
    Tm c (nv c a) (nv c R.rdfType) (nv c (R.owl s)) := by
  simp only [R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
  rw [typ_meta hm (by decide)]; trivial

mutual
theorem ann_GH (h : OHyp c) : ∀ (ann : Annotation), (∀ u ∈ ann.uses, u ∈ c.O.uses) →
    ∀ (owner : Option Nat) (path : List Nat) (y : Node), GH c (ann.toRDF owner path y)
  | .mk [] AP av, hu, _, _, _ =>
    GH_cons (ap_free h (hu _ (by simp [Annotation.uses])) _ _) GH_nil
  | .mk (a :: as) AP av, hu, owner, path, y => by
    simp only [Annotation.toRDF]
    refine GH_cons (ap_free h (hu _ (by simp [Annotation.uses])) _ _) (GH_cons (type_top mk_annotation _)
      (GH_cons (free_owl pk_annotatedSource _ _) (GH_cons (free_owl pk_annotatedProperty _ _)
        (GH_cons (free_owl pk_annotatedTarget _ _) (annL_GH h (a :: as) (fun u hu' => hu u ?_) _ _ _ 0)))))
    simp only [Annotation.uses, List.mem_cons]; exact Or.inr hu'
theorem annL_GH (h : OHyp c) : ∀ (anns : List Annotation), (∀ u ∈ Annotation.usesL anns, u ∈ c.O.uses) →
    ∀ (owner : Option Nat) (path : List Nat) (y : Node) (j : Nat),
      GH c (Annotation.toRDFL owner path y j anns)
  | [], _, _, _, _, _ => GH_nil
  | a :: as, hu, owner, path, y, j => by
    simp only [Annotation.toRDFL]
    exact GH_append (ann_GH h a (fun u hu' => hu u (by simp [Annotation.usesL, hu'])) _ _ _)
      (annL_GH h as (fun u hu' => hu u (by simp [Annotation.usesL, hu'])) _ _ _ _)
end

theorem reifyAll_GH (h : OHyp c) {k : Nat} {anns : List Annotation}
    (hu : ∀ u ∈ Annotation.usesL anns, u ∈ c.O.uses) : ∀ (i : Nat) (ts : Graph),
    GH c (reifyAll k anns i ts)
  | _, [] => GH_nil
  | i, t :: ts => by
    simp only [reifyAll, reify]
    refine GH_append (GH_append ?_ (annL_GH h anns hu _ _ _ _)) (reifyAll_GH h hu (i + 1) ts)
    exact GH_cons (type_top mk_axiom _) (GH_cons (free_owl pk_annotatedSource _ _)
      (GH_cons (free_owl pk_annotatedProperty _ _) (GH_cons (free_owl pk_annotatedTarget _ _) GH_nil)))

theorem annAxiom_GH (h : OHyp c) {k : Nat} {a : AnnAxiom}
    (hm : GH c ((a.ax.toRDF k).mains ++ (a.ax.toRDF k).side))
    (hu : ∀ u ∈ Annotation.usesL a.anns, u ∈ c.O.uses) : GH c (a.toRDF k) := by
  obtain ⟨anns, ax⟩ := a
  cases anns with
  | nil => exact hm
  | cons an as =>
    cases hn : (ax.toRDF k).node with
    | none =>
      simp only [AnnAxiom.toRDF, hn]
      exact GH_append hm (reifyAll_GH h hu _ _)
    | some x =>
      simp only [AnnAxiom.toRDF, hn]
      exact GH_append hm (annL_GH h _ hu _ _ _ _)

/-- The hypotheses on O1 and J for the graph. -/
structure GHyp (c : Ctx) : Prop where
  o : OHyp c
  sat : c.J.Satisfies c.O
  rl : c.O.InRL
  noAnn : c.O.NoAnnotationPropertyAxioms
  anon : ∀ x ∈ c.O.anons, c.keep (c.J.ind (.anon x))

theorem axFacts (h : GHyp c) {a : AnnAxiom} (ha : a ∈ c.O.axioms) : AxFacts c a.ax := by
  have hax : a.ax ∈ c.O.axs := List.mem_map.2 ⟨a, ha, rfl⟩
  have hu : ∀ u ∈ a.uses, u ∈ c.O.uses := fun u hu =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, hu⟩)
  refine ⟨h.rl.2.1.1 a ha, h.rl.1 a ha, List.all_eq_true.1 h.rl.2.2.2.2.2.2.2.1 _ hax,
    fun u hu' => hu u (List.mem_append_left _ hu'), fun lt hl => ?_, fun x hx => h.anon x ?_,
    h.noAnn _ hax, h.sat _ hax⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hl⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hx⟩)

theorem axiomsRDF_mem : ∀ (k : Nat) (l : List AnnAxiom) {t : Triple}, t ∈ axiomsRDF k l →
    ∃ (i : Nat) (a : AnnAxiom), l[i]? = some a ∧ t ∈ a.toRDF (k + i)
  | _, [], _, ht => by simp [axiomsRDF] at ht
  | k, a :: l, t, ht => by
    simp only [axiomsRDF, List.mem_append] at ht
    rcases ht with ht | ht
    · exact ⟨0, a, rfl, by simpa using ht⟩
    · obtain ⟨i, a', ha', ht'⟩ := axiomsRDF_mem (k + 1) l ht
      exact ⟨i + 1, a', by simpa using ha', by rwa [show k + (i + 1) = k + 1 + i by omega]⟩

theorem header_GH (h : OHyp c) : GH c c.O.headerRDF := by
  unfold Ontology.headerRDF
  refine GH_cons (type_top mk_ontology _) (GH_append (GH_append ?_ ?_) ?_)
  · split
    · exact GH_cons (free_owl pk_versionIRI _ _) GH_nil
    · exact GH_nil
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact free_owl pk_imports _ _
  · exact annL_GH h _ (fun u hu => List.mem_append_right _ hu) _ _ _ _

/-- RDF(O1) holds in the structure. -/
theorem graph_holds (h : GHyp c) : GH c (RDF c.O) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact header_GH h.o t ht
  · obtain ⟨k, a, hk, ht⟩ := axiomsRDF_mem 0 c.O.axioms ht
    rw [Nat.zero_add] at ht
    have ha := List.mem_of_getElem? hk
    have hl : locate c.O [k] = some (.ax a.ax) := by simp [locate, hk]
    refine annAxiom_GH h.o (otherAxiom_rdf h.o hl (axFacts h ha)) (fun u hu => ?_) t ht
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_right _ hu⟩)

/-- So FO(RDF(O1)) holds, under both readings. -/
theorem FO_holds (h : GHyp c) (rd : Reading) (ρ : Var → E c) :
    (rd.FO (RDF c.O)).sat (model c (β c)) ρ := by
  have hv : ∀ n : Node, (model c (β c)).nodeVal (β c) n = nv c n := fun n => by cases n <;> rfl
  have hg : (model c (β c)).GraphHolds (β c) (RDF c.O) := fun t ht => by
    rw [hv, hv, hv]; exact graph_holds h t ht
  cases rd
  · exact sat_FOex.2 ⟨_, hg⟩
  · exact sat_FOsk.2 hg

end Sound
end Full
end OwlRlPr1
