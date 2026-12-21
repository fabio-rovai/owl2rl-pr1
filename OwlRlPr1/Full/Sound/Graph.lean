import OwlRlPr1.Full.Sound.Good

/-!
# RDF(O1) holds in the structure: class expressions and data ranges

The mapping names each generated blank node by the position of the rule
application that creates it (`Full/RDF.lean`). `locate O p` walks the
position back to the subexpression it names, and `β` gives each blank node
the term of that subexpression: an inverse property, a class expression, a
data range, the list of the remaining members of a sequence, the node of an
n-ary disjointness or difference axiom, or a negative property assertion.

This file proves that every triple of the translation of a property
expression, a data range or a class expression of O1 holds under `β`, and
that its main node denotes the term of the expression. The inversion the
proof rests on is the definition of `locate`: the child at position `i :: p`
is the `i`-th child of the subexpression at `p`.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound

/-- Syntactic objects at a position. -/
inductive Sub where
  | ax (a : Axiom)
  | ce (CE : ClassExpr)
  | ope (P : OPE)
  | dr (DR : DataRange)
  | ces (l : List ClassExpr)
  | opes (l : List OPE)
  | key (ops : List OPE) (dps : List IRI)
  | inds (l : List Individual)
  | dps (l : List IRI)
  | drs (l : List DataRange)
  | lits (l : List Literal)
  | facets (l : List (IRI × Literal))
  | facet (f : IRI × Literal)

/-- The children of an axiom, by the positions of `Axiom.toRDF`. -/
def axChild : Axiom → Nat → Option Sub
  | .subClassOf CE1 _, 0 => some (.ce CE1)
  | .subClassOf _ CE2, 1 => some (.ce CE2)
  | .equivalentClasses CEs, 0 => some (.ces CEs)
  | .disjointClasses CEs, 0 => some (.ces CEs)
  | .disjointUnion _ CEs, 0 => some (.ces CEs)
  | .subObjectPropertyOf P1 _, 0 => some (.ope P1)
  | .subObjectPropertyOf _ P2, 1 => some (.ope P2)
  | .subObjectPropertyChainOf ch _, 0 => some (.opes ch)
  | .subObjectPropertyChainOf _ P, 1 => some (.ope P)
  | .equivalentObjectProperties Ps, 0 => some (.opes Ps)
  | .disjointObjectProperties Ps, 0 => some (.opes Ps)
  | .inverseObjectProperties P1 _, 0 => some (.ope P1)
  | .inverseObjectProperties _ P2, 1 => some (.ope P2)
  | .objectPropertyDomain P _, 0 => some (.ope P)
  | .objectPropertyDomain _ CE, 1 => some (.ce CE)
  | .objectPropertyRange P _, 0 => some (.ope P)
  | .objectPropertyRange _ CE, 1 => some (.ce CE)
  | .functionalObjectProperty P, 0 => some (.ope P)
  | .inverseFunctionalObjectProperty P, 0 => some (.ope P)
  | .reflexiveObjectProperty P, 0 => some (.ope P)
  | .irreflexiveObjectProperty P, 0 => some (.ope P)
  | .symmetricObjectProperty P, 0 => some (.ope P)
  | .asymmetricObjectProperty P, 0 => some (.ope P)
  | .transitiveObjectProperty P, 0 => some (.ope P)
  | .disjointDataProperties Ps, 0 => some (.dps Ps)
  | .dataPropertyDomain _ CE, 1 => some (.ce CE)
  | .dataPropertyRange _ DR, 1 => some (.dr DR)
  | .datatypeDefinition _ DR, 1 => some (.dr DR)
  | .hasKey _ ops dps, 0 => some (.key ops dps)
  | .hasKey CE _ _, 1 => some (.ce CE)
  | .differentIndividuals as, 0 => some (.inds as)
  | .classAssertion CE _, 1 => some (.ce CE)
  | .negativeObjectPropertyAssertion P _ _, 0 => some (.ope P)
  | _, _ => none

/-- The children of a class expression, by the positions of `ClassExpr.toRDF`. -/
def ceChild : ClassExpr → Nat → Option Sub
  | .objectIntersectionOf CEs, 0 => some (.ces CEs)
  | .objectUnionOf CEs, 0 => some (.ces CEs)
  | .objectComplementOf CE, 0 => some (.ce CE)
  | .objectOneOf as, 0 => some (.inds as)
  | .objectSomeValuesFrom P _, 0 => some (.ope P)
  | .objectSomeValuesFrom _ CE, 1 => some (.ce CE)
  | .objectAllValuesFrom P _, 0 => some (.ope P)
  | .objectAllValuesFrom _ CE, 1 => some (.ce CE)
  | .objectHasValue P _, 0 => some (.ope P)
  | .objectHasSelf P, 0 => some (.ope P)
  | .objectMinCardinality _ P, 0 => some (.ope P)
  | .objectMaxCardinality _ P, 0 => some (.ope P)
  | .objectExactCardinality _ P, 0 => some (.ope P)
  | .objectMinCardinalityQ _ P _, 0 => some (.ope P)
  | .objectMinCardinalityQ _ _ CE, 1 => some (.ce CE)
  | .objectMaxCardinalityQ _ P _, 0 => some (.ope P)
  | .objectMaxCardinalityQ _ _ CE, 1 => some (.ce CE)
  | .objectExactCardinalityQ _ P _, 0 => some (.ope P)
  | .objectExactCardinalityQ _ _ CE, 1 => some (.ce CE)
  | .dataSomeValuesFrom Ps _, 0 => some (.dps Ps)
  | .dataSomeValuesFrom _ DR, 1 => some (.dr DR)
  | .dataAllValuesFrom Ps _, 0 => some (.dps Ps)
  | .dataAllValuesFrom _ DR, 1 => some (.dr DR)
  | .dataMinCardinalityQ _ _ DR, 1 => some (.dr DR)
  | .dataMaxCardinalityQ _ _ DR, 1 => some (.dr DR)
  | .dataExactCardinalityQ _ _ DR, 1 => some (.dr DR)
  | _, _ => none

/-- The children of a data range, by the positions of `DataRange.toRDF`. -/
def drChild : DataRange → Nat → Option Sub
  | .intersectionOf DRs, 0 => some (.drs DRs)
  | .unionOf DRs, 0 => some (.drs DRs)
  | .complementOf DR, 0 => some (.dr DR)
  | .oneOf lts, 0 => some (.lits lts)
  | .datatypeRestriction _ fs, 0 => some (.facets fs)
  | _, _ => none

def Sub.child : Sub → Nat → Option Sub
  | .ax a, i => axChild a i
  | .ce CE, i => ceChild CE i
  | .dr DR, i => drChild DR i
  | .ces l, i => l[i]?.map .ce
  | .opes l, i => l[i]?.map .ope
  | .key ops _, i => ops[i]?.map .ope
  | .drs l, i => l[i]?.map .dr
  | .facets l, i => l[i]?.map .facet
  | _, _ => none

/-- The subexpression at a position: axiom `k` is at `[k]`, and the `i`-th
child of the object at `p` is at `i :: p`. -/
def locate (O : Ontology) : List Nat → Option Sub
  | [] => none
  | [k] => (O.axioms[k]?).map fun a => .ax a.ax
  | i :: p@(_ :: _) => (locate O p).bind (·.child i)

theorem locate_cons {O : Ontology} {p : List Nat} (hp : p ≠ []) (i : Nat) :
    locate O (i :: p) = (locate O p).bind (·.child i) := by
  match p, hp with
  | _ :: _, _ => simp only [locate]

theorem locate_ne_nil {O : Ontology} {p : List Nat} {s : Sub} (h : locate O p = some s) : p ≠ [] := by
  rintro rfl; simp [locate] at h

theorem locate_child {O : Ontology} {p : List Nat} {s : Sub} (h : locate O p = some s) (i : Nat) :
    locate O (i :: p) = s.child i := by
  rw [locate_cons (locate_ne_nil h), h]; rfl

variable (c : Ctx)

/-- The node of an axiom of §2.3.3. -/
noncomputable def axNode : Axiom → E c
  | .disjointClasses CEs => .grp (CEs.map (valCE c))
  | .disjointObjectProperties Ps => .grp (Ps.map (valOPE c))
  | .disjointDataProperties Ps => .grp (Ps.map (valIRI c))
  | .differentIndividuals as => .grp (as.map (valInd c))
  | .negativeObjectPropertyAssertion P a1 a2 => .npa (valInd c a1) (valOPE c P) (valInd c a2)
  | .negativeDataPropertyAssertion P a lt => .npa (valInd c a) (valIRI c P) (litVal c lt)
  | _ => .junk

/-- The term of the blank node of a subexpression. -/
noncomputable def Sub.node : Sub → E c
  | .ce CE => .ce CE
  | .ope (.inv P) => .invP P
  | .dr DR => .dr DR
  | .ax a => axNode c a
  | _ => .junk

/-- The members of a sequence. -/
noncomputable def Sub.vals : Sub → List (E c)
  | .ces l => l.map (valCE c)
  | .opes l => l.map (valOPE c)
  | .key ops ds => ops.map (valOPE c) ++ ds.map (valIRI c)
  | .inds l => l.map (valInd c)
  | .dps l => l.map (valIRI c)
  | .drs l => l.map (valDR c)
  | .lits l => l.map (litVal c)
  | .facets l => l.map fun _ => .junk
  | _ => []

/-- The values of the blank nodes of RDF(O). -/
noncomputable def β : BNode → E c
  | .gen p => match locate c.O p with
    | some s => s.node c
    | none => .junk
  | .cell q j => listVal c ((match locate c.O q with
    | some s => s.vals c
    | none => []).drop j)
  | .anon x => valInd c (.anon x)
  | _ => .junk

/-- The value of a node. -/
noncomputable abbrev nv (n : Node) : E c := cst c (β c) n

/-- Every triple of a graph holds. -/
def GH (G : Graph) : Prop := ∀ t ∈ G, Tm c (nv c t.s) (nv c t.p) (nv c t.o)

variable {c}

theorem nv_gen {p : List Nat} {s : Sub} (h : locate c.O p = some s) : nv c (.bnode (.gen p)) = s.node c := by
  simp [nv, cst, β, h]

theorem nv_cell {q : List Nat} {s : Sub} (h : locate c.O q = some s) (j : Nat) :
    nv c (.bnode (.cell q j)) = listVal c ((s.vals c).drop j) := by
  simp [nv, cst, β, h]

@[simp] theorem nv_iri (i : IRI) : nv c (.iri i) = valIRI c i := rfl
@[simp] theorem nv_lit (lt : Literal) : nv c (.lit lt) = litVal c lt := rfl

theorem nv_ind (a : Individual) : nv c a.node = valInd c a := by
  cases a <;> rfl

theorem GH_nil : GH c [] := fun _ h => absurd h (List.not_mem_nil)

theorem GH_append {G G' : Graph} (h : GH c G) (h' : GH c G') : GH c (G ++ G') := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact h t ht
  · exact h' t ht

theorem GH_cons {t : Triple} {G : Graph} (h : Tm c (nv c t.s) (nv c t.p) (nv c t.o)) (h' : GH c G) :
    GH c (t :: G) := by
  intro t' ht'
  rcases List.mem_cons.1 ht' with rfl | ht'
  · exact h
  · exact h' t' ht'

theorem GH_append_iff {G G' : Graph} : GH c (G ++ G') ↔ GH c G ∧ GH c G' :=
  ⟨fun h => ⟨fun t ht => h t (List.mem_append_left _ ht), fun t ht => h t (List.mem_append_right _ ht)⟩,
   fun h => GH_append h.1 h.2⟩

/-- A translated element: its main node denotes `v` and its triples hold. -/
def Elt (ng : Node × Graph) (v : E c) : Prop := nv c ng.1 = v ∧ GH c ng.2

/-- Translated elements, pointwise. -/
inductive Elts : List (Node × Graph) → List (E c) → Prop
  | nil : Elts [] []
  | cons {ng : Node × Graph} {v : E c} {l : List (Node × Graph)} {vs : List (E c)} :
      Elt ng v → Elts l vs → Elts (ng :: l) (v :: vs)

theorem Elts.append {l l' : List (Node × Graph)} {vs vs' : List (E c)} (h : Elts l vs)
    (h' : Elts l' vs') : Elts (l ++ l') (vs ++ vs') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem GH_triplesOf {l : List (Node × Graph)} {vs : List (E c)} (h : Elts l vs) :
    GH c (triplesOf l) := by
  induction h with
  | nil => exact GH_nil
  | cons h _ ih => exact GH_append h.2 ih

theorem map_fst_of {l : List (Node × Graph)} {vs : List (E c)} (h : Elts l vs) :
    (l.map Prod.fst).map (nv c) = vs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h.1, ← ih]

/-- `T(SEQ y1 ... yn)`: the cells denote the remaining members. -/
theorem seq_ok (q : List Nat) :
    ∀ (l : List (Node × Graph)) (vs : List (E c)) (j : Nat), Elts l vs →
      (∀ i, nv c (.bnode (.cell q (j + i))) = listVal c (vs.drop i)) →
      GH c (seqRDF q j l).2 ∧ nv c (seqRDF q j l).1 = listVal c vs
  | [], [], _, _, _ => ⟨GH_nil, rfl⟩
  | (n, g) :: rest, v :: vs, j, .cons hv hr, hβ => by
    have ih := seq_ok q rest vs (j + 1) hr (fun i => by
      have := hβ (i + 1); rw [show j + (i + 1) = j + 1 + i by omega] at this; simpa using this)
    have h0 : nv c (.bnode (.cell q j)) = .lst (v :: vs) := by
      have := hβ 0; rw [Nat.add_zero, List.drop_zero] at this; exact this
    simp only [seqRDF]
    refine ⟨GH_append hv.2 (GH_cons ?_ (GH_cons ?_ ih.1)), h0⟩
    · simp only [R.rdfFirst, nv_iri, valIRI_rdf, Tm_ent, pk_first, h0, hv.1]
      exact ⟨vs, rfl⟩
    · simp only [R.rdfRest, nv_iri, valIRI_rdf, Tm_ent, pk_rest, h0, ih.2]
      exact ⟨v, vs, rfl, rfl⟩

/-- The sequence of the subexpression at `q`. -/
theorem seq_at {q : List Nat} {s : Sub} (hq : locate c.O q = some s) {l : List (Node × Graph)}
    (h : Elts l (s.vals c)) :
    GH c (seqRDF q 0 l).2 ∧ nv c (seqRDF q 0 l).1 = listVal c (s.vals c) :=
  seq_ok q l _ 0 h fun i => by rw [Nat.zero_add, nv_cell hq]

/-! ## Property expressions -/

theorem valIRI_of_objPropI {P : IRI} (h : isObjPropI c P) : valIRI c P = .ent P := by
  unfold valIRI
  rw [if_neg]
  simp only [indName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, not_and]
  intro _ hall
  rcases hall _ h.2 with h1 | h1
  · exact h1 rfl
  · cases h1

theorem ope_rdf {P : OPE} {p : List Nat} (hl : locate c.O p = some (.ope P))
    (hP : isObjProp c (valOPE c P)) : Elt (P.toRDF p) (valOPE c P) := by
  cases P with
  | op P => exact ⟨rfl, GH_nil⟩
  | inv P =>
    have hP' : isObjPropI c P := hP
    refine ⟨nv_gen hl, GH_cons ?_ GH_nil⟩
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_inv,
      valIRI_of_objPropI hP']
    exact ⟨Or.inl hP', Or.inl hP', fun a b => by simp [pext, hP']⟩

theorem opeL_rdf (q : List Nat) :
    ∀ (Ps : List OPE) (j : Nat), (∀ i P, Ps[i]? = some P → locate c.O ((j + i) :: q) = some (.ope P)) →
      (∀ P ∈ Ps, isObjProp c (valOPE c P)) → Elts (mapIdx OPE.toRDF q j Ps) (Ps.map (valOPE c))
  | [], _, _, _ => .nil
  | P :: Ps, j, hl, hP => by
    simp only [mapIdx, List.map_cons]
    refine .cons (ope_rdf (by simpa using hl 0 P rfl) (hP P (by simp))) ?_
    exact opeL_rdf q Ps (j + 1) (fun i P' h => by
      have := hl (i + 1) P' (by simpa using h); rwa [show j + (i + 1) = j + 1 + i by omega] at this)
      (fun P' h => hP P' (by simp [h]))

/-! ## Data ranges -/

theorem drL_eq : ∀ (q : List Nat) (j : Nat) (DRs : List DataRange),
    DataRange.toRDFL q j DRs = mapIdx DataRange.toRDF q j DRs
  | _, _, [] => by simp [DataRange.toRDFL, mapIdx]
  | q, j, _ :: DRs => by simp [DataRange.toRDFL, mapIdx, drL_eq q (j + 1) DRs]

theorem ceL_eq : ∀ (q : List Nat) (j : Nat) (CEs : List ClassExpr),
    ClassExpr.toRDFL q j CEs = mapIdx ClassExpr.toRDF q j CEs
  | _, _, [] => by simp [ClassExpr.toRDFL, mapIdx]
  | q, j, _ :: CEs => by simp [ClassExpr.toRDFL, mapIdx, ceL_eq q (j + 1) CEs]

mutual
theorem dr_rdf : ∀ {DR : DataRange} {p : List Nat}, locate c.O p = some (.dr DR) → GoodDR DR →
    Elt (DR.toRDF p) (valDR c DR)
  | .datatype DT, _, _, _ => ⟨rfl, GH_nil⟩
  | .intersectionOf DRs, p, hl, ⟨_, hg⟩ => by
    have hl0 : locate c.O (0 :: p) = some (.drs DRs) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 (drL_rdf (0 :: p) DRs 0 (fun i DR h => by
      rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h]) hg)
    refine ⟨nv_gen hl, ?_⟩
    simp only [DataRange.toRDF]
    refine GH_cons ?_ (GH_cons ?_ hs.1)
    · simp only [nv_gen hl, Sub.node, R.rdfType, R.rdfsDatatype, nv_iri, valIRI_rdf, valIRI_rdfs,
        Tm_ent, pk_type]
      rw [typ_meta mk_datatype (by decide)]; trivial
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_int, hs.2]
      refine ⟨_, rfl, fun x => ?_⟩
      simp only [Sub.vals, typ_dr, dx, dxAll_iff, List.forall_mem_map]
      exact forall₂_congr fun DR hDR => (typ_goodDR (GoodDRAll_iff.1 hg DR hDR) x).symm
  | .unionOf _, _, _, h | .complementOf _, _, _, h | .oneOf _, _, _, h
  | .datatypeRestriction _ _, _, _, h => absurd h id
theorem drL_rdf (q : List Nat) : ∀ (DRs : List DataRange) (j : Nat),
    (∀ i DR, DRs[i]? = some DR → locate c.O ((j + i) :: q) = some (.dr DR)) → GoodDRAll DRs →
    Elts (DataRange.toRDFL q j DRs) (DRs.map (valDR c))
  | [], _, _, _ => .nil
  | DR :: DRs, j, hl, ⟨h1, h2⟩ => by
    simp only [DataRange.toRDFL, List.map_cons]
    refine .cons (dr_rdf (by simpa using hl 0 DR rfl) h1) ?_
    exact drL_rdf q DRs (j + 1) (fun i DR' h => by
      have := hl (i + 1) DR' (by simpa using h); rwa [show j + (i + 1) = j + 1 + i by omega] at this) h2
end

/-! ## Class expressions -/

theorem typ_class_of {CE : ClassExpr} (hg : Good c CE) :
    typ c (.ce CE) (.ent (.owl "Class")) := by
  rw [typ_meta mk_cls (by decide)]
  exact ⟨fun i h => (by cases h), fun y hy => good_obj hg hy⟩

theorem restr_ok {p : List Nat} {X : ClassExpr} (hl : locate c.O p = some (.ce X)) (hw : WK c X)
    {prop : Node × Graph} {v : E c} (hprop : Elt prop v) (hrp : rProp c X = some v) {rest : Graph}
    (hrest : GH c rest) : Elt (restriction (.bnode (.gen p)) prop rest) (Dom.ce X : E c) := by
  refine ⟨nv_gen hl, ?_⟩
  simp only [restriction]
  refine GH_cons ?_ (GH_cons ?_ (GH_append hprop.2 hrest))
  · simp only [nv_gen hl, Sub.node, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
    rw [typ_meta mk_restriction (by decide)]; trivial
  · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_onProp, hprop.1]
    exact ⟨X, rfl, hw, hrp⟩

theorem inds_elts : ∀ (as : List Individual),
    Elts (c := c) (as.map fun a => (a.node, ([] : Graph))) (as.map (valInd c))
  | [] => .nil
  | a :: as => .cons ⟨nv_ind a, GH_nil⟩ (inds_elts as)

theorem iris_elts : ∀ (Ps : List IRI),
    Elts (c := c) (Ps.map fun P => (Node.iri P, ([] : Graph))) (Ps.map (valIRI c))
  | [] => .nil
  | _ :: Ps => .cons ⟨rfl, GH_nil⟩ (iris_elts Ps)

mutual
theorem ce_rdf : ∀ {CE : ClassExpr} {p : List Nat}, locate c.O p = some (.ce CE) → Good c CE →
    Elt (CE.toRDF p) (valCE c CE)
  | .cls _, _, _, _ => ⟨rfl, GH_nil⟩
  | .objectIntersectionOf CEs, p, hl, hg => by
    obtain ⟨hne, hga⟩ := hg
    have hl0 : locate c.O (0 :: p) = some (.ces CEs) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 (ceL_rdf (0 :: p) CEs 0 (fun i CE h => by
      rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h]) hga)
    refine ⟨nv_gen hl, ?_⟩
    simp only [ClassExpr.toRDF]
    refine GH_cons ?_ (GH_cons ?_ hs.1)
    · simp only [nv_gen hl, Sub.node, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      exact typ_class_of (CE := .objectIntersectionOf CEs) ⟨hne, hga⟩
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_int, hs.2]
      refine ⟨_, rfl, fun x => ?_⟩
      simp only [Sub.vals, typ_ce, cx, cxAll_iff, List.forall_mem_map]
      exact forall₂_congr fun CE hCE => (typ_good (GoodAll_iff.1 hga CE hCE) x).symm
  | .objectUnionOf CEs, p, hl, hga => by
    have hl0 : locate c.O (0 :: p) = some (.ces CEs) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 (ceL_rdf (0 :: p) CEs 0 (fun i CE h => by
      rw [Nat.zero_add, locate_child hl0]; simp [Sub.child, h]) hga)
    refine ⟨nv_gen hl, ?_⟩
    simp only [ClassExpr.toRDF]
    refine GH_cons ?_ (GH_cons ?_ hs.1)
    · simp only [nv_gen hl, Sub.node, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      exact typ_class_of (CE := .objectUnionOf CEs) hga
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_uni, hs.2]
      refine ⟨_, rfl, fun x => ?_⟩
      simp only [Sub.vals, typ_ce, cx, cxAny_iff, List.mem_map]
      constructor
      · rintro ⟨CE, hCE, hx⟩
        exact ⟨_, ⟨CE, hCE, rfl⟩, (typ_good (GoodAll_iff.1 hga CE hCE) x).2 hx⟩
      · rintro ⟨_, ⟨CE, hCE, rfl⟩, hx⟩
        exact ⟨CE, hCE, (typ_good (GoodAll_iff.1 hga CE hCE) x).1 hx⟩
  | .objectComplementOf CE, p, hl, hg => by
    have hl0 : locate c.O (0 :: p) = some (.ce CE) := by rw [locate_child hl]; rfl
    have ih := ce_rdf hl0 hg
    refine ⟨nv_gen hl, ?_⟩
    simp only [ClassExpr.toRDF]
    refine GH_cons ?_ (GH_cons ?_ ih.2)
    · simp only [nv_gen hl, Sub.node, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      exact typ_class_of (CE := .objectComplementOf CE) hg
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_com, ih.1]
      intro x ⟨h1, h2⟩
      exact h1.2 ((typ_good (CE := CE) hg x).1 h2)
  | .objectOneOf as, p, hl, hg => by
    have hl0 : locate c.O (0 :: p) = some (.inds as) := by rw [locate_child hl]; rfl
    have hs := seq_at hl0 (inds_elts as)
    refine ⟨nv_gen hl, ?_⟩
    simp only [ClassExpr.toRDF]
    refine GH_cons ?_ (GH_cons ?_ hs.1)
    · simp only [nv_gen hl, Sub.node, R.rdfType, R.owl, nv_iri, valIRI_rdf, valIRI_owl, Tm_ent, pk_type]
      exact typ_class_of (CE := .objectOneOf as) hg
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_oneOf, hs.2]
      refine ⟨_, rfl, fun e he => ?_⟩
      simp only [Sub.vals, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      exact ⟨a, ha, rfl⟩
  | .objectSomeValuesFrom P CE, p, hl, ⟨hP, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.ce CE) := by rw [locate_child hl]; rfl
    have ih := ce_rdf hl1 hg
    refine restr_ok hl ⟨hP, good_nonMeta hg⟩ (ope_rdf (by rw [locate_child hl]; rfl) hP) rfl
      (GH_cons ?_ ih.2)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_svf, ih.1]
    exact ⟨_, rfl, ⟨hP, good_nonMeta hg⟩, rfl⟩
  | .objectAllValuesFrom P CE, p, hl, ⟨hP, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.ce CE) := by rw [locate_child hl]; rfl
    have ih := ce_rdf hl1 hg
    refine restr_ok hl ⟨hP, good_nonMeta hg⟩ (ope_rdf (by rw [locate_child hl]; rfl) hP) rfl
      (GH_cons ?_ ih.2)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_avf, ih.1]
    exact ⟨_, rfl, ⟨hP, good_nonMeta hg⟩, rfl⟩
  | .objectHasValue P a, p, hl, ⟨hP, ha⟩ => by
    refine restr_ok hl hP (ope_rdf (by rw [locate_child hl]; rfl) hP) rfl (GH_cons ?_ GH_nil)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_hv, nv_ind]
    exact ⟨_, rfl, hP, rfl⟩
  | .objectMaxCardinality n P, p, hl, ⟨hP, hn⟩ => by
    refine restr_ok hl ⟨hP, hn⟩ (ope_rdf (by rw [locate_child hl]; rfl) hP) rfl (GH_cons ?_ GH_nil)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_maxc, nnInt_eq, nv_lit]
    exact ⟨_, rfl, ⟨hP, hn⟩, rfl⟩
  | .objectMaxCardinalityQ n P CE, p, hl, ⟨hP, hn, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.ce CE) := by rw [locate_child hl]; rfl
    have ih := ce_rdf hl1 hg
    have hw : WK c (.objectMaxCardinalityQ n P CE) := ⟨hP, hn, good_nonMeta hg⟩
    refine restr_ok hl hw (ope_rdf (by rw [locate_child hl]; rfl) hP) rfl
      (GH_cons ?_ (GH_cons ?_ ih.2))
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_maxqc, nnInt_eq, nv_lit]
      exact ⟨_, rfl, hw, rfl⟩
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_onClass, ih.1]
      exact ⟨_, rfl, hw, rfl⟩
  | .dataSomeValuesFrom [P] DR, p, hl, ⟨hP, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.dr DR) := by rw [locate_child hl]; rfl
    have ih := dr_rdf hl1 hg
    have hw : WK c (.dataSomeValuesFrom [P] DR) := ⟨hP, goodDR_isRL hg⟩
    refine restr_ok hl hw (prop := (.iri P, [])) ⟨rfl, GH_nil⟩ rfl (GH_cons ?_ ih.2)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_svf, ih.1]
    exact ⟨_, rfl, hw, rfl⟩
  | .dataAllValuesFrom [P] DR, p, hl, ⟨hP, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.dr DR) := by rw [locate_child hl]; rfl
    have ih := dr_rdf hl1 hg
    have hw : WK c (.dataAllValuesFrom [P] DR) := ⟨hP, goodDR_isRL hg⟩
    refine restr_ok hl hw (prop := (.iri P, [])) ⟨rfl, GH_nil⟩ rfl (GH_cons ?_ ih.2)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_avf, ih.1]
    exact ⟨_, rfl, hw, rfl⟩
  | .dataHasValue P lt, p, hl, ⟨hP, _⟩ => by
    refine restr_ok hl hP (prop := (.iri P, [])) ⟨rfl, GH_nil⟩ rfl (GH_cons ?_ GH_nil)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_hv, Literal.node, nv_lit]
    exact ⟨_, rfl, hP, rfl⟩
  | .dataMaxCardinality n P, p, hl, ⟨hP, hn⟩ => by
    refine restr_ok hl ⟨hP, hn⟩ (prop := (.iri P, [])) ⟨rfl, GH_nil⟩ rfl (GH_cons ?_ GH_nil)
    simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_maxc, nnInt_eq, nv_lit]
    exact ⟨_, rfl, ⟨hP, hn⟩, rfl⟩
  | .dataMaxCardinalityQ n P DR, p, hl, ⟨hP, hn, hg⟩ => by
    have hl1 : locate c.O (1 :: p) = some (.dr DR) := by rw [locate_child hl]; rfl
    have ih := dr_rdf hl1 hg
    have hw : WK c (.dataMaxCardinalityQ n P DR) := ⟨hP, hn, goodDR_isRL hg⟩
    refine restr_ok hl hw (prop := (.iri P, [])) ⟨rfl, GH_nil⟩ rfl (GH_cons ?_ (GH_cons ?_ ih.2))
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_maxqc, nnInt_eq, nv_lit]
      exact ⟨_, rfl, hw, rfl⟩
    · simp only [nv_gen hl, Sub.node, R.owl, nv_iri, valIRI_owl, Tm_ent, pk_onDR, ih.1]
      exact ⟨_, rfl, hw, rfl⟩
  | .objectHasSelf _, _, _, h | .objectMinCardinality _ _, _, _, h
  | .objectExactCardinality _ _, _, _, h | .objectMinCardinalityQ _ _ _, _, _, h
  | .objectExactCardinalityQ _ _ _, _, _, h | .dataMinCardinality _ _, _, _, h
  | .dataExactCardinality _ _, _, _, h | .dataMinCardinalityQ _ _ _, _, _, h
  | .dataExactCardinalityQ _ _ _, _, _, h => absurd h id
  | .dataSomeValuesFrom [] _, _, _, h | .dataSomeValuesFrom (_ :: _ :: _) _, _, _, h
  | .dataAllValuesFrom [] _, _, _, h | .dataAllValuesFrom (_ :: _ :: _) _, _, _, h => absurd h id
theorem ceL_rdf (q : List Nat) : ∀ (CEs : List ClassExpr) (j : Nat),
    (∀ i CE, CEs[i]? = some CE → locate c.O ((j + i) :: q) = some (.ce CE)) → GoodAll c CEs →
    Elts (ClassExpr.toRDFL q j CEs) (CEs.map (valCE c))
  | [], _, _, _ => .nil
  | CE :: CEs, j, hl, ⟨h1, h2⟩ => by
    simp only [ClassExpr.toRDFL, List.map_cons]
    refine .cons (ce_rdf (by simpa using hl 0 CE rfl) h1) ?_
    exact ceL_rdf q CEs (j + 1) (fun i CE' h => by
      have := hl (i + 1) CE' (by simpa using h); rwa [show j + (i + 1) = j + 1 + i by omega] at this) h2
end

end Sound
end Full
end OwlRlPr1
