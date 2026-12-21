import OwlRlPr1.Full.Complete.Lits
import OwlRlPr1.Full.Complete.Statement

/-!
# The completeness direction of PR1

`complete`: under `CompleteHyp`, if O1 entails O2 under the Direct Semantics,
then FO(RDF(O1)) ∪ R entails FO(RDF(O2)), for every datatype map and both
readings of the premise, with R all instances of all 78 rules.
`complete_on` needs only the instances of the four literal-ranging datatype
rules for the literals of RDF(O1) and RDF(O2), and `complete_data` covers the
second variant of repair (b).

The proof does not build the least fixpoint of the rules. Take any
structure `M` and assignment satisfying R ∪ FO(RDF(O1)); `Ctx.J` reads a
Direct interpretation off `M` (`Complete/Interp.lean`), the axiom lemmas show
that it is a model of O1, so it is a model of O2, and each triple of RDF(O2)
is then read back as a fact of `M`. When O1 is inconsistent no such `M`
exists, which is the case where `false` is derivable.

`CompleteHyp` lists what the proof uses; `PR1Repaired2Hyp` and
`PR1RepairedHyp` with repair (e) imply it. Repair (a) (no anonymous
individuals), the punning condition, the exclusion of annotation property
axioms from O1 and the import conditions are not needed for this direction.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open Pinned.Rules

/-! ## Datatype definitions -/

mutual
/-- The meaning of an OWL 2 RL data range on one data value, from D alone. -/
def drExtD (D : DatatypeMap) : DataRange → D.Val ⊕ Unit → Prop
  | .datatype DT => fun d => DT = V.rdfsLiteral ∨ ∃ v, d = .inl v ∧ D.ndt DT = true ∧ D.vs DT v
  | .intersectionOf DRs => drExtDAll D DRs
  | .unionOf _ | .complementOf _ | .oneOf _ | .datatypeRestriction _ _ => fun _ => False
def drExtDAll (D : DatatypeMap) : List DataRange → D.Val ⊕ Unit → Prop
  | [] => fun _ => True
  | DR :: DRs => fun d => drExtD D DR d ∧ drExtDAll D DRs d
end

theorem drExtDAll_iff (D : DatatypeMap) :
    ∀ (DRs : List DataRange) d, drExtDAll D DRs d ↔ ∀ DR ∈ DRs, drExtD D DR d
  | [], _ => by simp [drExtDAll]
  | _ :: DRs, d => by simp [drExtDAll, drExtDAll_iff D DRs d]

/-- The extension of the datatypes O defines. -/
def dtxOf (D : DatatypeMap) (O : Ontology) : IRI → D.Val ⊕ Unit → Prop :=
  fun DT d => ∃ DR, Axiom.datatypeDefinition DT DR ∈ O.axs ∧ drExtD D DR d

theorem filterMap_count_unique {α β : Type} [BEq β] [LawfulBEq β] (f : α → Option β) (b : β) :
    ∀ (l : List α) {x y : α}, x ∈ l → y ∈ l → f x = some b → f y = some b →
      (l.filterMap f).count b = 1 → x = y
  | [], _, _, h, _, _, _, _ => nomatch h
  | z :: l, x, y, hx, hy, hfx, hfy, hc => by
    have hmem : ∀ w, w ∈ l → f w = some b → 0 < (l.filterMap f).count b := fun w hw hfw =>
      List.count_pos_iff.2 (List.mem_filterMap.2 ⟨w, hw, hfw⟩)
    by_cases hxz : x = z
    · subst hxz
      by_cases hyz : y = x
      · exact hyz.symm
      · have hy' : y ∈ l := by simpa [hyz] using hy
        rw [List.filterMap_cons, hfx, List.count_cons] at hc
        have := hmem y hy' hfy
        simp at hc; omega
    · by_cases hyz : y = z
      · subst hyz
        have hx' : x ∈ l := by simpa [hxz] using hx
        rw [List.filterMap_cons, hfy, List.count_cons] at hc
        have := hmem x hx' hfx
        simp at hc; omega
      · have hx' : x ∈ l := by simpa [hxz] using hx
        have hy' : y ∈ l := by simpa [hyz] using hy
        have h1 := hmem x hx' hfx
        have hc' : (l.filterMap f).count b = 1 := by
          rw [List.filterMap_cons] at hc
          split at hc
          · exact hc
          · rw [List.count_cons] at hc
            split at hc <;> omega
        exact filterMap_count_unique f b l hx' hy' hfx hfy hc'

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

mutual
theorem dr_ext_iff : ∀ (DR : DataRange), DR.isRL = true → DR.wf = true →
    (∀ u ∈ DR.uses, K.GoodUse u) → ∀ ys, DR.ext K.J ys ↔ ∃ y, ys = [y] ∧ drExtD D DR y
  | .datatype DT, hrl, _, hg, ys => by
    have hrl' : DT ∈ rlDatatypes := by simpa [DataRange.isRL] using hrl
    have hgd : GoodDT D DT := hg (DT, .datatype) (by simp [DataRange.uses])
    show (∃ y, ys = [y] ∧ K.J.dt DT y) ↔ _
    rcases hgd hrl' with rfl | hn
    · simp [Interp.dt, drExtD]
    · have hl : DT ≠ V.rdfsLiteral := by
        intro h; subst h; simp [D.ndt_literal] at hn
      simp only [Interp.dt, hl, if_false, hn, if_true, drExtD, false_or, true_and]
      constructor
      · rintro ⟨y, rfl, v, rfl, hv⟩; exact ⟨_, rfl, v, rfl, hv⟩
      · rintro ⟨y, rfl, v, rfl, hv⟩; exact ⟨_, rfl, v, rfl, hv⟩
  | .intersectionOf DRs, hrl, hwf, hg, ys => by
    simp only [DataRange.isRL] at hrl
    simp only [DataRange.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have ih := dr_ext_iffL DRs hrl hwf.1.2 (by simpa [DataRange.uses] using hg)
    show DataRange.extAll K.J DRs ys ↔ ∃ y, ys = [y] ∧ drExtDAll D DRs y
    rw [DataRange.extAll_iff]
    obtain ⟨DR₀, hDR₀⟩ : ∃ DR₀, DR₀ ∈ DRs := by
      cases DRs with
      | nil => simp at hwf
      | cons DR _ => exact ⟨DR, by simp⟩
    constructor
    · intro hall
      obtain ⟨y, rfl, -⟩ := (ih DR₀ hDR₀ ys).1 (hall DR₀ hDR₀)
      refine ⟨y, rfl, (drExtDAll_iff D DRs y).2 fun DR hDR => ?_⟩
      obtain ⟨y', hy', h'⟩ := (ih DR hDR [y]).1 (hall DR hDR)
      simp only [List.cons.injEq, and_true] at hy'
      subst hy'; exact h'
    · rintro ⟨y, rfl, hy⟩ DR hDR
      exact (ih DR hDR [y]).2 ⟨y, rfl, (drExtDAll_iff D DRs y).1 hy DR hDR⟩
  | .unionOf _, hrl, _, _, _ => by simp [DataRange.isRL] at hrl
  | .complementOf _, hrl, _, _, _ => by simp [DataRange.isRL] at hrl
  | .oneOf _, hrl, _, _, _ => by simp [DataRange.isRL] at hrl
  | .datatypeRestriction _ _, hrl, _, _, _ => by simp [DataRange.isRL] at hrl
theorem dr_ext_iffL : ∀ (DRs : List DataRange), DataRange.isRLAll DRs = true →
    DataRange.wfAll DRs = true → (∀ u ∈ DataRange.usesL DRs, K.GoodUse u) →
    ∀ DR ∈ DRs, ∀ ys, DR.ext K.J ys ↔ ∃ y, ys = [y] ∧ drExtD D DR y
  | [], _, _, _ => fun _ h => nomatch h
  | DR :: DRs, hrl, hwf, hg => by
    simp only [DataRange.isRLAll, Bool.and_eq_true] at hrl
    simp only [DataRange.wfAll, Bool.and_eq_true] at hwf
    simp only [DataRange.usesL, List.mem_append] at hg
    have h1 := dr_ext_iff DR hrl.1 hwf.1 (fun u hu => hg u (Or.inl hu))
    have h2 := dr_ext_iffL DRs hrl.2 hwf.2 (fun u hu => hg u (Or.inr hu))
    intro DR' hDR'
    simp only [List.mem_cons] at hDR'
    rcases hDR' with rfl | hDR'
    · exact h1
    · exact h2 DR' hDR'
end

theorem sat_datatypeDefinition {O : Ontology} (hdtx : K.dtx = dtxOf D O) {DT : IRI} {DR : DataRange}
    (hn : D.ndt DT = false) (hl : DT ≠ V.rdfsLiteral)
    (huniq : ∀ DR', Axiom.datatypeDefinition DT DR' ∈ O.axs → DR' = DR)
    (hmem : Axiom.datatypeDefinition DT DR ∈ O.axs)
    (hrl : DR.isRL = true) (hwf : DR.wf = true) (hg : ∀ u ∈ DR.uses, K.GoodUse u) :
    K.J.sat (.datatypeDefinition DT DR) := by
  show ∀ ys, (∃ y, ys = [y] ∧ K.J.dt DT y) ↔ DR.ext K.J ys
  intro ys
  rw [K.dr_ext_iff DR hrl hwf hg]
  have hdt : ∀ y, K.J.dt DT y ↔ drExtD D DR y := by
    intro y
    show (if DT = V.rdfsLiteral then True else if D.ndt DT = true then _ else K.dtx DT y) ↔ _
    rw [if_neg hl, if_neg (by simp [hn]), hdtx]
    constructor
    · rintro ⟨DR', h', hy⟩; rw [huniq DR' h'] at hy; exact hy
    · intro hy; exact ⟨DR, hmem, hy⟩
  constructor
  · rintro ⟨y, rfl, hy⟩; exact ⟨y, rfl, (hdt y).1 hy⟩
  · rintro ⟨y, rfl, hy⟩; exact ⟨y, rfl, (hdt y).2 hy⟩

/-! ## The term interpretation is a model of O1 -/

theorem reinterp_J : K.J.reinterp (fun x => K.q (.bnode (.anon x))) = K.J := by
  unfold Interp.reinterp
  congr

theorem rl_lit_dt : ∀ DT ∈ rlDatatypes, DT = V.rdfsLiteral ∨ DT ∈ owl2DatatypeMapIRIs := by
  decide

/-- The vocabulary of an axiom of O is good in every model of RDF(O) and the
rules. -/
theorem good_of_typing {O : Ontology} (hG : K.Holds (RDF O)) (hgr : O.RLGrammar) (hty : O.Typing)
    (hmap : O.OverMap D) (hfr : O.FreshDatatypes D) {a : AnnAxiom} (ha : a ∈ O.axioms) :
    ∀ u ∈ a.ax.uses, K.GoodUse u := by
  have hax : a.ax ∈ O.axs := List.mem_map.2 ⟨a, ha, rfl⟩
  intro u hu
  have hU : u ∈ O.axiomUses := List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hu⟩
  have hU' : u ∈ O.uses := List.mem_append_left _ hU
  have hdecl : u.2 = .individual ∨ O.declared u = true := by
    have := List.all_eq_true.1 hty.1 u hU
    simpa using this
  have decl_holds : ∀ e : Entity, e.use ∈ O.decls → K.T e.toRDF.s e.toRDF.p e.toRDF.o := by
    intro e he
    simp only [Ontology.decls, List.mem_flatMap] at he
    obtain ⟨ax, hax', hm⟩ := he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hax'
    cases hbx : b.ax with
    | declaration e' =>
      rw [hbx] at hm
      simp only [List.mem_singleton] at hm
      have he' : e' = e := by
        cases e <;> cases e' <;> simp_all [Entity.use]
      subst he'
      obtain ⟨k, hk⟩ := rdf_mem_of_axiom (O := O) hb
      rw [hbx] at hk
      exact hG _ (hk _ (by simp [Axiom.toRDF]))
    | _ => rw [hbx] at hm; simp at hm
  obtain ⟨i, kd⟩ := u
  cases kd with
  | cls =>
    show K.GoodClass i
    rcases hdecl with h | h
    · cases h
    simp only [Ontology.declared, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (decl_holds (.cls i) h))
    · simp [builtinDecls, owl2DatatypeMapIRIs, builtinAnnotationProperties] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  | objectProperty =>
    show K.GoodOP i
    have hx := hgr.2.1 _ hU' (Or.inl rfl)
    simp only [rlExcludedProperties, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    rcases hdecl with h | h
    · cases h
    simp only [Ontology.declared, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact decl_holds (.objectProperty i) h
    · simp [builtinDecls, owl2DatatypeMapIRIs, builtinAnnotationProperties] at h
      rcases h with h | h
      · exact absurd h hx.1
      · exact absurd h hx.2.1
  | dataProperty =>
    show K.GoodDP i
    have hx := hgr.2.1 _ hU' (Or.inr rfl)
    simp only [rlExcludedProperties, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hx
    refine ⟨hx.2.2.1, hx.2.2.2, ?_⟩
    rcases hdecl with h | h
    · cases h
    simp only [Ontology.declared, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact decl_holds (.dataProperty i) h
    · simp [builtinDecls, owl2DatatypeMapIRIs, builtinAnnotationProperties] at h
      rcases h with h | h
      · exact absurd h hx.2.2.1
      · exact absurd h hx.2.2.2
  | datatype =>
    show GoodDT D i
    intro hrl
    have hdt : i ∈ O.datatypes := List.mem_flatMap.2 ⟨a.ax, hax, Axiom.dt_of_uses _ _ hu⟩
    rcases hmap.2 i hdt with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨-, hl, hm⟩ := hfr i h
      rcases rl_lit_dt i hrl with h' | h'
      · exact absurd h' hl
      · exact absurd h' hm
  | annotationProperty => trivial
  | individual => trivial

end Ctx

/-! ## The hypotheses -/

/-- What the completeness direction uses, apart from repair (b). -/
structure CoreHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop where
  wf1 : O1.WellFormed
  grammar1 : O1.RLGrammar
  typing1 : O1.Typing
  dtr1 : O1.DatatypeRestrictions
  map1 : O1.OverMap D
  fresh1 : O1.FreshDatatypes D
  rl2 : O2.InRL
  map2 : O2.OverMap D
  imports2 : O2.NoImports
  o2 : O2.RepairedO2

/-- What the completeness direction uses, with the first variant of repair
(b). -/
structure CompleteHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop extends CoreHyp D O1 O2 where
  noQDMax1 : O1.NoQualifiedDataMax

theorem CompleteHyp.of_repaired2 {D : DatatypeMap} {O1 O2 : Ontology}
    (h : PR1Repaired2Hyp D O1 O2) : CompleteHyp D O1 O2 :=
  ⟨⟨h.base.rl1.1, h.base.rl1.2.1, h.base.rl1.2.2.1, h.base.rl1.2.2.2.2.1, h.base.map1, h.fresh1,
    h.base.rl2, h.base.map2, h.base.imports2, h.base.o2⟩, h.base.noQDMax1⟩

theorem CoreHyp.of_repairedData2 {D : DatatypeMap} {O1 O2 : Ontology}
    (h : PR1RepairedData2Hyp D O1 O2) : CoreHyp D O1 O2 :=
  ⟨h.base.rl1.1, h.base.rl1.2.1, h.base.rl1.2.2.1, h.base.rl1.2.2.2.2.1, h.base.map1, h.fresh1,
    h.base.rl2, h.base.map2, h.base.imports2, h.base.o2⟩

/-! ## Reading O2 back -/

theorem chainPairs_cases (p : Node) :
    ∀ (l : List Node) (t : Triple), t ∈ chainPairs p l →
      ∃ i, ∃ h : i + 1 < l.length, t = ⟨l[i], p, l[i + 1]⟩
  | [], _, h => nomatch h
  | [_], _, h => nomatch h
  | x :: y :: rest, t, h => by
    simp only [chainPairs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := chainPairs_cases p (y :: rest) t h
      exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- What J says about a PR1 assertion is a fact of `M`: its triples, and the
declaration triples of the classes and properties it uses. -/
theorem o2_assertion (f : NodeID → K.J.Obj) {ax : Axiom} (hpr : ax.isPR1Assertion = true)
    (hrl : ax.isRL = true) (hwf : ax.wf = true)
    (hex : ∀ u ∈ ax.uses, (u.2 = .objectProperty ∨ u.2 = .dataProperty) →
      u.1 ∉ rlExcludedProperties)
    (hlit : ∀ lt ∈ ax.lits, (D.value lt).isSome = true ∧ K.L lt) (hs : (K.J.reinterp f).sat ax)
    (k : Nat) :
    (∀ (β' : BNode → K.M.D), ∀ t ∈ (ax.toRDF k).mains ++ (ax.toRDF k).side,
      K.M.T (K.M.nodeVal β' t.s) (K.M.nodeVal β' t.p) (K.M.nodeVal β' t.o)) ∧
    (∀ C, (C, Kind.cls) ∈ ax.uses → K.T (.iri C) R.rdfType (R.owl "Class")) ∧
    (∀ P, (P, Kind.objectProperty) ∈ ax.uses → K.T (.iri P) R.rdfType (R.owl "ObjectProperty")) ∧
    (∀ P, (P, Kind.dataProperty) ∈ ax.uses → K.T (.iri P) R.rdfType (R.owl "DatatypeProperty")) := by
  cases ax with
  | classAssertion CE a =>
    cases CE <;> try (simp [Axiom.isPR1Assertion] at hpr; done)
    rename_i C
    cases a with
    | anon _ => simp [Axiom.isPR1Assertion] at hpr
    | named i =>
      have hC : C ≠ V.owlThing := by simpa [Axiom.isRL, ClassExpr.isSuper] using hrl
      have hs' : K.clsN C (.iri i) := hs
      rcases hs' with h | ⟨-, hdec, hT⟩
      · exact absurd h hC
      refine ⟨fun β' t ht => ?_, fun C' hC' => ?_, fun P hP => ?_, fun P hP => ?_⟩
      · simp only [Axiom.toRDF, ClassExpr.toRDF, List.append_nil, List.mem_singleton] at ht
        subst ht; exact hT
      · simp [Axiom.uses, ClassExpr.uses, Individual.uses] at hC'; subst hC'; exact hdec
      · simp [Axiom.uses, ClassExpr.uses, Individual.uses] at hP
      · simp [Axiom.uses, ClassExpr.uses, Individual.uses] at hP
  | objectPropertyAssertion P a₁ a₂ =>
    cases P with
    | inv _ => simp [Axiom.isPR1Assertion] at hpr
    | op P =>
      cases a₁ with
      | anon _ => simp [Axiom.isPR1Assertion] at hpr
      | named i =>
        cases a₂ with
        | anon _ => simp [Axiom.isPR1Assertion] at hpr
        | named j =>
          have hx := hex (P, .objectProperty) (by simp [Axiom.uses, OPE.uses, OPE.name]) (Or.inl rfl)
          simp only [rlExcludedProperties, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hx
          have hs' : K.opN P (.iri i) (.iri j) := hs
          rcases hs' with h | ⟨-, hdec, hT⟩
          · exact absurd h hx.1
          refine ⟨fun β' t ht => ?_, fun C hC => ?_, fun P' hP' => ?_, fun P' hP' => ?_⟩
          · simp only [Axiom.toRDF, List.append_nil, List.mem_singleton] at ht
            subst ht; exact hT
          · simp [Axiom.uses, OPE.uses, Individual.uses] at hC
          · simp [Axiom.uses, OPE.uses, OPE.name, Individual.uses] at hP'; subst hP'; exact hdec
          · simp [Axiom.uses, OPE.uses, Individual.uses] at hP'
  | dataPropertyAssertion P a lt =>
    cases a with
    | anon _ => simp [Axiom.isPR1Assertion] at hpr
    | named i =>
      have hx := hex (P, .dataProperty) (by simp [Axiom.uses]) (Or.inr rfl)
      simp only [rlExcludedProperties, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hx
      obtain ⟨hsome, hL⟩ := hlit lt (by simp [Axiom.lits])
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      have hs' : K.dpN P (.iri i) (K.J.lit lt) := hs
      rw [K.lit_J hv] at hs'
      rcases hs' with h | ⟨-, hdec, lt', hL', hv', hT⟩
      · exact absurd h hx.2.2.1
      refine ⟨fun β' t ht => ?_, fun C hC => ?_, fun P' hP' => ?_, fun P' hP' => ?_⟩
      · simp only [Axiom.toRDF, List.append_nil, List.mem_singleton] at ht
        subst ht
        exact K.rel_o (Or.inr (K.lit_sameAs hL' hL hv' hv)) hT
      · simp [Axiom.uses, Individual.uses] at hC
      · simp [Axiom.uses, Individual.uses] at hP'
      · simp [Axiom.uses, Individual.uses] at hP'; subst hP'; exact hdec
  | sameIndividual as =>
    have hnamed : ∀ a ∈ as, ∃ x, a = .named x := by
      intro a ha
      have := List.all_eq_true.1 (by simpa [Axiom.isPR1Assertion] using hpr) a ha
      cases a with
      | named x => exact ⟨x, rfl⟩
      | anon _ => simp at this
    simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hnd := List.pairwise_iff_getElem.1 hwf.2
    refine ⟨fun β' t ht => ?_, fun C hC => ?_, fun P hP => ?_, fun P hP => ?_⟩
    · simp only [Axiom.toRDF, List.append_nil] at ht
      obtain ⟨i, hi, rfl⟩ := chainPairs_cases _ _ _ ht
      have hi' : i + 1 < as.length := by simpa using hi
      have heq : (K.J.reinterp f).ind as[i] = (K.J.reinterp f).ind as[i + 1] :=
        hs i (i + 1) _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi')
      obtain ⟨x, hx⟩ := hnamed _ (List.getElem_mem (show i < as.length by omega))
      obtain ⟨y, hy⟩ := hnamed _ (List.getElem_mem hi')
      have hne : as[i] ≠ as[i + 1] := hnd i (i + 1) (by omega) hi' (by omega)
      rw [hx, hy] at heq hne
      simp only [List.getElem_map, hx, hy, Individual.node]
      have hr := K.q_eq.1 heq
      rcases hr with h | h
      · exact absurd (by cases h; rfl) hne
      · exact h
    · simp only [Axiom.uses, List.mem_flatMap] at hC
      obtain ⟨a, ha, hC⟩ := hC
      obtain ⟨x, rfl⟩ := hnamed a ha
      simp [Individual.uses] at hC
    · simp only [Axiom.uses, List.mem_flatMap] at hP
      obtain ⟨a, ha, hP⟩ := hP
      obtain ⟨x, rfl⟩ := hnamed a ha
      simp [Individual.uses] at hP
    · simp only [Axiom.uses, List.mem_flatMap] at hP
      obtain ⟨a, ha, hP⟩ := hP
      obtain ⟨x, rfl⟩ := hnamed a ha
      simp [Individual.uses] at hP
  | _ => simp [Axiom.isPR1Assertion] at hpr

end Ctx

/-! ## The rules from `RLTheoryOn` -/

/-- Tables 4-7 from the instances of the rules (which `RLTheoryOn` does not
restrict). -/
theorem rules47_of_on {D : DatatypeMap} {G : Graph} {M : Structure}
    (h : ∀ (nm : RuleName) (r : Rule), nm.InstOn D G r → r.Holds M) :
    T4 M ∧ T5 M ∧ T6 M ∧ T7 M :=
  ⟨⟨h .eqRef _ rfl, h .eqSym _ rfl, h .eqTrans _ rfl, h .eqRepS _ rfl, h .eqRepP _ rfl,
     h .eqRepO _ rfl, h .eqDiff1 _ rfl,
     fun n i j hi hij hjn => h .eqDiff2 _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     fun n i j hi hij hjn => h .eqDiff3 _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩,
   ⟨fun ap hap => h .prpAp _ ⟨ap, hap, rfl⟩, h .prpDom _ rfl, h .prpRng _ rfl, h .prpFp _ rfl,
     h .prpIfp _ rfl, h .prpIrp _ rfl, h .prpSymp _ rfl, h .prpAsyp _ rfl, h .prpTrp _ rfl,
     h .prpSpo1 _ rfl, fun n hn => h .prpSpo2 _ ⟨n, hn, rfl⟩, h .prpEqp1 _ rfl,
     h .prpEqp2 _ rfl, h .prpPdw _ rfl,
     fun n i j hi hij hjn => h .prpAdp _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     h .prpInv1 _ rfl, h .prpInv2 _ rfl, fun n hn => h .prpKey _ ⟨n, hn, rfl⟩,
     h .prpNpa1 _ rfl, h .prpNpa2 _ rfl⟩,
   ⟨h .clsThing _ rfl, h .clsNothing1 _ rfl, h .clsNothing2 _ rfl,
     fun n hn => h .clsInt1 _ ⟨n, hn, rfl⟩, fun n hn => h .clsInt2 _ ⟨n, hn, rfl⟩,
     fun n i hi hin => h .clsUni _ ⟨n, i, hi, hin, rfl⟩, h .clsCom _ rfl, h .clsSvf1 _ rfl,
     h .clsSvf2 _ rfl, h .clsAvf _ rfl, h .clsHv1 _ rfl, h .clsHv2 _ rfl, h .clsMaxc1 _ rfl,
     h .clsMaxc2 _ rfl, h .clsMaxqc1 _ rfl, h .clsMaxqc2 _ rfl, h .clsMaxqc3 _ rfl,
     h .clsMaxqc4 _ rfl, fun n hn => h .clsOo _ ⟨n, hn, rfl⟩⟩,
   ⟨h .caxSco _ rfl, h .caxEqc1 _ rfl, h .caxEqc2 _ rfl, h .caxDw _ rfl,
     fun n i j hi hij hjn => h .caxAdc _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩⟩

/-- The datatype rules of `RLTheoryOn D G`, for the literals of `G`. -/
theorem dtOn_of_on {D : DatatypeMap} {G : Graph} {M : Structure}
    (h : ∀ (nm : RuleName) (r : Rule), nm.InstOn D G r → r.Holds M) :
    DtOn D (fun lt => lt ∈ G.lits) M :=
  ⟨fun lt dt v h0 h1 h2 h3 => h .dtType2 _ ⟨lt, dt, v, h0, h1, h2, h3, rfl⟩,
   fun lt₁ lt₂ v h0 h0' h1 h2 => h .dtEq _ ⟨lt₁, lt₂, v, h0, h0', h1, h2, rfl⟩,
   fun lt₁ lt₂ v₁ v₂ h0 h0' h1 h2 h3 => h .dtDiff _ ⟨lt₁, lt₂, v₁, v₂, h0, h0', h1, h2, h3, rfl⟩,
   fun lt dt v h0 h1 h2 h3 => h .dtNotType _ ⟨lt, dt, v, h0, h1, h2, h3, rfl⟩⟩

theorem lits_append_left {G₁ G₂ : Graph} {lt : Literal} (h : lt ∈ G₁.lits) :
    lt ∈ (G₁ ++ G₂).lits := by
  simp only [Graph.lits, List.flatMap_append, List.mem_append] at h ⊢
  exact Or.inl h

theorem lits_append_right {G₁ G₂ : Graph} {lt : Literal} (h : lt ∈ G₂.lits) :
    lt ∈ (G₁ ++ G₂).lits := by
  simp only [Graph.lits, List.flatMap_append, List.mem_append] at h ⊢
  exact Or.inr h

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- What the axiom-level lemmas need holds of every axiom of O1, at the
index of its triples in RDF(O1). -/
theorem axOK_of_mem {O1 : Ontology} (hG : K.Holds (RDF O1))
    (hlits : ∀ lt ∈ (RDF O1).lits, K.L lt) (wf1 : O1.WellFormed) (grammar1 : O1.RLGrammar)
    (typing1 : O1.Typing) (map1 : O1.OverMap D) (fresh1 : O1.FreshDatatypes D)
    (hq : ∀ ax ∈ O1.axs, K.QD ax.hasQDataMax) {a : AnnAxiom} (ha : a ∈ O1.axioms) :
    ∃ k, K.AxOK a.ax k := by
  have hax : a.ax ∈ O1.axs := List.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨k, hk⟩ := rdf_mem_of_axiom ha
  exact ⟨k,
    { rl := grammar1.1 a ha
      wf := wf1 a ha
      qd := hq a.ax hax
      uses := K.good_of_typing hG grammar1 typing1 map1 fresh1 ha
      lits := fun lt hlt => ⟨map1.1 lt
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hlt⟩)),
        hlits lt (lit_mem_rdf ha hlt)⟩
      holds := fun t ht => hG t (hk t ht) }⟩

/-- Every axiom of O1 other than a key holds in J, for an OWL 2 RL ontology
O1 whose triples hold in `M` and whose literals are covered by the datatype
rules. -/
theorem sat_of_mem {O1 : Ontology} (hdtx : K.dtx = dtxOf D O1) (hG : K.Holds (RDF O1))
    (hlits : ∀ lt ∈ (RDF O1).lits, K.L lt) (wf1 : O1.WellFormed) (grammar1 : O1.RLGrammar)
    (typing1 : O1.Typing) (dtr1 : O1.DatatypeRestrictions) (map1 : O1.OverMap D)
    (fresh1 : O1.FreshDatatypes D) (hq : ∀ ax ∈ O1.axs, K.QD ax.hasQDataMax) :
    ∀ ax ∈ O1.axs, (∀ CE ops dps, ax ≠ .hasKey CE ops dps) → K.J.sat ax := by
  intro ax hax hnk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hax
  have huses := K.good_of_typing hG grammar1 typing1 map1 fresh1 ha
  obtain ⟨k, hok⟩ := K.axOK_of_mem hG hlits wf1 grammar1 typing1 map1 fresh1 hq ha
  refine K.sat_axiom hok ?_ (fun CE ops dps h => absurd h (hnk CE ops dps))
  intro DT DR hdd
  have hrl := hok.rl
  have hwf := hok.wf
  rw [hdd] at hax hrl hwf huses ⊢
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf, Bool.and_eq_true] at hwf
  have hdef : DT ∈ O1.definedDatatypes := List.mem_filterMap.2 ⟨_, hax, rfl⟩
  obtain ⟨hn, hl, hm⟩ := fresh1 DT hdef
  have hDT : DT ∈ O1.datatypes :=
    List.mem_flatMap.2 ⟨_, hax, by simp [Axiom.datatypes]⟩
  have hcount : O1.definedDatatypes.count DT = 1 := by
    have := dtr1.1 DT hDT
    have hl' : (DT == V.rdfsLiteral) = false := by simpa using hl
    have hm' : owl2DatatypeMapIRIs.contains DT = false := by simpa using hm
    rw [hl', hm'] at this
    simp only [List.count_cons, List.count_nil] at this
    by_cases hc : (O1.definedDatatypes.count DT == 1) = true
    · simpa using hc
    · simp [hc] at this
  exact K.sat_datatypeDefinition hdtx hn hl
    (fun DR' h' => by
      have := filterMap_count_unique _ DT O1.axs h' hax rfl rfl hcount
      cases this; rfl)
    hax hrl hwf.2 (fun u hu => huses u (by simp [Axiom.uses, hu]))

/-- J is a model of O1, for an OWL 2 RL ontology O1 whose triples hold in
`M` and whose literals are covered by the datatype rules, when `M` also
satisfies prp-key. -/
theorem j_model {O1 : Ontology} (hdtx : K.dtx = dtxOf D O1) (hG : K.Holds (RDF O1))
    (hlits : ∀ lt ∈ (RDF O1).lits, K.L lt) (wf1 : O1.WellFormed) (grammar1 : O1.RLGrammar)
    (typing1 : O1.Typing) (dtr1 : O1.DatatypeRestrictions) (map1 : O1.OverMap D)
    (fresh1 : O1.FreshDatatypes D) (hq : ∀ ax ∈ O1.axs, K.QD ax.hasQDataMax)
    (h19 : ∀ n, 1 ≤ n → (Rules.prpKey n).Holds K.M) :
    IsModel K.J O1 := by
  have hsat : ∀ ax ∈ O1.axs, K.J.sat ax := by
    intro ax hax
    by_cases hk : ∃ CE ops dps, ax = .hasKey CE ops dps
    · obtain ⟨CE, ops, dps, rfl⟩ := hk
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 hax
      obtain ⟨k, hok⟩ := K.axOK_of_mem hG hlits wf1 grammar1 typing1 map1 fresh1 hq ha
      rw [hae] at hok
      exact K.sat_hasKey h19 hok
    · exact K.sat_of_mem hdtx hG hlits wf1 grammar1 typing1 dtr1 map1 fresh1 hq ax hax
        (fun CE ops dps h => hk ⟨CE, ops, dps, h⟩)
  exact ⟨fun x => K.q (.bnode (.anon x)), by rw [K.reinterp_J]; exact hsat⟩

end Ctx

/-! ## The theorem -/

/-- Completeness for any rule set `Rs` that contains the 78 rules, when O1
has no qualified data maximum cardinality or `Rs` has cls-maxdqc1 and
cls-maxdqc2. -/
theorem complete_gen (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology) (Rs : Theory)
    (hRL : ∀ φ, RLTheoryOn D (RDF O1 ++ RDF O2) φ → Rs φ) (h : CoreHyp D O1 O2)
    (hq : O1.NoQualifiedDataMax ∨ (Rs Rules.clsMaxdqc1.toFormula ∧ Rs Rules.clsMaxdqc2.toFormula))
    (hE : DEntails D O1 O2) : FOEntails (Rs.add (rd.FO (RDF O1))) (FOex (RDF O2)) := by
  intro M ρ hΓ
  have hI : ∀ (nm : RuleName) (r : Rule), nm.InstOn D (RDF O1 ++ RDF O2) r → r.Holds M :=
    fun nm r hr => (Rule.sat_toFormula r M ρ).1 (hΓ _ (Or.inr (hRL _ ⟨nm, r, hr, rfl⟩)))
  have hF : (FOex (RDF O1)).sat M ρ := by
    have := hΓ _ (Or.inl rfl)
    cases rd
    · exact this
    · exact FOsk_imp_FOex M ρ this
  obtain ⟨β, hβ⟩ := sat_FOex.1 hF
  have hR := rules47_of_on hI
  let K : Ctx D := ⟨M, β, ⟨hR.1, T5K.of_T5 hR.2.1, hR.2.2⟩, _, dtOn_of_on hI, dtxOf D O1⟩
  have hG : K.Holds (RDF O1) := hβ
  have hM1 : IsModel K.J O1 := K.j_model rfl hG (fun _ h => lits_append_left h) h.wf1 h.grammar1
    h.typing1 h.dtr1 h.map1 h.fresh1 (fun ax hax => by
      rcases hq with hq | ⟨h₁, h₂⟩
      · exact Or.inl (hq ax hax)
      · exact Or.inr ⟨(Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr h₁)),
          (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr h₂))⟩) hR.2.1.t5_r19
  obtain ⟨f', hf'⟩ := hE K.J hM1
  -- the facts of O2's assertions
  have hfacts : ∀ a ∈ O2.axioms, a.ax.isPR1Assertion = true → ∀ k, _ :=
    fun a ha hpr k => K.o2_assertion f' hpr (h.rl2.2.1.1 a ha) (h.rl2.1 a ha)
      (fun u hu hk => h.rl2.2.1.2.1 u (List.mem_append_left _
        (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hu⟩)) hk)
      (fun lt hlt => ⟨h.map2.1 lt
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hlt⟩)),
        lits_append_right (lit_mem_rdf ha hlt)⟩)
      (hf' a.ax (List.mem_map.2 ⟨a, ha, rfl⟩)) k
  -- the header
  let h₁ : Node := match O1.header with
    | some (i, _) => .iri i
    | none => .bnode .header
  have hhdr : K.T h₁ R.rdfType (R.owl "Ontology") :=
    hG ⟨h₁, R.rdfType, R.owl "Ontology"⟩ (List.mem_append_left _ (List.mem_cons_self ..))
  let β' : BNode → M.D := fun b => if b = .header then K.val h₁ else β b
  refine sat_FOex.2 ⟨β', ?_⟩
  intro t ht
  simp only [RDF, List.mem_append] at ht
  rcases ht with ht | ht
  · have hh : O2.headerRDF = [⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩] := by
      have h2 := h.o2.2
      have h3 : O2.imports = [] := h.imports2
      simp [Ontology.headerRDF, h2.1, h2.2, h3, Annotation.toRDFL]
    rw [hh, List.mem_singleton] at ht
    subst ht
    show M.T (β' .header) _ _
    simp only [β', if_true]
    exact hhdr
  · obtain ⟨a, ha, k, hk⟩ := axiomsRDF_cases _ _ _ ht
    obtain ⟨hanns, hrep⟩ := h.o2.1 a ha
    rw [AnnAxiom.toRDF_of_nil a k hanns] at hk
    simp only [Ontology.repairedO2Axiom, Bool.or_eq_true] at hrep
    rcases hrep with hpr | hdecl
    · exact (hfacts a ha hpr k).1 β' t hk
    · cases hax : a.ax with
      | declaration e =>
        rw [hax] at hdecl hk
        simp only [Axiom.toRDF, List.append_nil, List.mem_singleton] at hk
        subst hk
        have huse : ∃ b ∈ O2.axioms, b.ax.isPR1Assertion = true ∧ e.use ∈ b.ax.uses := by
          cases e <;> simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
            Bool.false_and, reduceCtorEq, Bool.true_and] at hdecl <;>
            first
            | (obtain ⟨b, hb, hpr, hu⟩ := hdecl
               obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
               exact ⟨b', hb', hpr, hu⟩)
            | exact absurd hdecl (by simp)
        obtain ⟨b, hb, hpr, hu⟩ := huse
        have hf := hfacts b hb hpr 0
        cases e with
        | cls C => exact hf.2.1 C hu
        | objectProperty P => exact hf.2.2.1 P hu
        | dataProperty P => exact hf.2.2.2 P hu
        | datatype _ => simp at hdecl
        | annotationProperty _ => simp at hdecl
        | namedIndividual _ => simp at hdecl
      | _ => rw [hax] at hdecl; simp at hdecl

/-- **Completeness.** Under `CompleteHyp`, if O1 entails O2 under the Direct
Semantics with respect to D, then FO(RDF(O1)) ∪ R entails FO(RDF(O2)), for
the rules of all six tables, every datatype map and both readings. -/
theorem complete (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology) (h : CompleteHyp D O1 O2)
    (hE : DEntails D O1 O2) : FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_gen D rd O1 O2 (RLTheory D) (RLTheoryOn_sub D _) h.toCoreHyp (Or.inl h.noQDMax1) hE

/-- **Completeness with the datatype rules on the literals of the two
graphs**: dt-type2, dt-eq, dt-diff and dt-not-type are needed only for the
literals of RDF(O1) and RDF(O2) (`RLTheoryOn`). -/
theorem complete_on (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology) (h : CompleteHyp D O1 O2)
    (hE : DEntails D O1 O2) :
    FOEntails ((RLTheoryOn D (RDF O1 ++ RDF O2)).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_gen D rd O1 O2 _ (fun _ h => h) h.toCoreHyp (Or.inl h.noQDMax1) hE

/-- **Completeness with the two data rules**: qualified data maximum
cardinalities may stay in O1 when R has cls-maxdqc1 and cls-maxdqc2. -/
theorem complete_data (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology) (h : CoreHyp D O1 O2)
    (hE : DEntails D O1 O2) : FOEntails ((RLTheoryData D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_gen D rd O1 O2 (RLTheoryData D) (fun φ h => Or.inl (RLTheoryOn_sub D _ φ h)) h
    (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩) hE

/-- **Completeness of `PR1Repaired2`**: the "only if" direction of Theorem PR1
with repairs (a) to (e), for every datatype map and both readings. -/
theorem pr1Repaired2_complete (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1Repaired2Hyp D O1 O2) :
    DEntails D O1 O2 → FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete D rd O1 O2 (CompleteHyp.of_repaired2 h)

/-- Completeness under `PR1RepairedHyp` when O1 has no `DatatypeDefinition`
axiom. -/
theorem pr1Repaired_complete_of_noDatatypeDefinition (D : DatatypeMap) (rd : Reading)
    (O1 O2 : Ontology) (h : PR1RepairedHyp D O1 O2) (hdd : O1.definedDatatypes = []) :
    DEntails D O1 O2 → FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  pr1Repaired2_complete D rd O1 O2 ⟨h, fun DT hDT => by rw [hdd] at hDT; nomatch hDT⟩

/-- **Completeness of `PR1RepairedData2`**: the "only if" direction with the
second variant of repair (b) and repair (e). -/
theorem pr1RepairedData2_complete (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1RepairedData2Hyp D O1 O2) :
    DEntails D O1 O2 → FOEntails ((RLTheoryData D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_data D rd O1 O2 (CoreHyp.of_repairedData2 h)

/-- `pr1Repaired2_complete` with the datatype rules on the literals of
RDF(O1) and RDF(O2) only. -/
theorem pr1Repaired2_complete_on (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1Repaired2Hyp D O1 O2) :
    DEntails D O1 O2 →
      FOEntails ((RLTheoryOn D (RDF O1 ++ RDF O2)).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_on D rd O1 O2 (CompleteHyp.of_repaired2 h)

/-- `PR1Repaired2` from its soundness half: completeness is proved here. -/
theorem pr1Repaired2_of_sound (D : DatatypeMap) (rd : Reading)
    (hs : ∀ O1 O2 : Ontology, PR1Repaired2Hyp D O1 O2 →
      FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2) :
    PR1Repaired2 D rd :=
  fun O1 O2 h => ⟨pr1Repaired2_complete D rd O1 O2 h, hs O1 O2 h⟩

/-- `PR1RepairedData2` from its soundness half. -/
theorem pr1RepairedData2_of_sound (D : DatatypeMap) (rd : Reading)
    (hs : ∀ O1 O2 : Ontology, PR1RepairedData2Hyp D O1 O2 →
      FOEntails ((RLTheoryData D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2) :
    PR1RepairedData2 D rd :=
  fun O1 O2 h => ⟨pr1RepairedData2_complete D rd O1 O2 h, hs O1 O2 h⟩

/-- An OWL 2 RL ontology over D with repairs (b) and (e). -/
structure RLOntologyHyp (D : DatatypeMap) (O : Ontology) : Prop where
  rl : O.InRL
  map : O.OverMap D
  noQDMax : O.NoQualifiedDataMax
  fresh : O.FreshDatatypes D

/-- **The rules detect inconsistency.** An OWL 2 RL ontology O1 with repairs
(b) and (e) that is inconsistent with respect to D makes FO(RDF(O1)) ∪ R
unsatisfiable, with the datatype rules on the literals of RDF(O1) only: it
entails `false`. -/
theorem inconsistent_complete (D : DatatypeMap) (rd : Reading) (O1 : Ontology)
    (h : RLOntologyHyp D O1) (hinc : ¬ Consistent D O1) :
    FOEntails ((RLTheoryOn D (RDF O1)).add (rd.FO (RDF O1))) .falsum := by
  intro M ρ hΓ
  have hI : ∀ (nm : RuleName) (r : Rule), nm.InstOn D (RDF O1) r → r.Holds M :=
    fun nm r hr => (Rule.sat_toFormula r M ρ).1 (hΓ _ (Or.inr ⟨nm, r, hr, rfl⟩))
  have hF : (FOex (RDF O1)).sat M ρ := by
    have := hΓ _ (Or.inl rfl)
    cases rd
    · exact this
    · exact FOsk_imp_FOex M ρ this
  obtain ⟨β, hβ⟩ := sat_FOex.1 hF
  have hR := rules47_of_on hI
  let K : Ctx D := ⟨M, β, ⟨hR.1, T5K.of_T5 hR.2.1, hR.2.2⟩, _, dtOn_of_on hI, dtxOf D O1⟩
  exact hinc ⟨K.J, K.j_model rfl hβ (fun _ h => h) h.rl.1 h.rl.2.1 h.rl.2.2.1 h.rl.2.2.2.2.1 h.map
    h.fresh (fun ax hax => Or.inl (h.noQDMax ax hax)) hR.2.1.t5_r19⟩

/-- The same with all instances of the rules. -/
theorem inconsistent_complete_all (D : DatatypeMap) (rd : Reading) (O1 : Ontology)
    (h : RLOntologyHyp D O1) (hinc : ¬ Consistent D O1) :
    FOEntails ((RLTheory D).add (rd.FO (RDF O1))) .falsum :=
  (inconsistent_complete D rd O1 h hinc).mono fun ψ hψ => by
    rcases hψ with rfl | hψ
    · exact Or.inl rfl
    · exact Or.inr (RLTheoryOn_sub D _ ψ hψ)

end Complete
end Full
end OwlRlPr1
