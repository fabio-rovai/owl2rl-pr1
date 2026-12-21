import OwlRlPr1.Bridge.Term
import OwlRlPr1.Bridge.Closure

/-!
# The yes side, the inconsistency side and the consistency side

**Yes.** `certCheck` runs OOCert's own checker `OOCert.checkCert` on its
asserted graph `A` and certificate, refuses the steps `armOK` refuses, and
checks that every asserted triple, decoded, is a triple of `G1`. `yesCheck`
adds that every triple of `G2`, with its blank nodes sent by a supplied `θ`,
is in `G1` or is the decoded conclusion of a step. Then:

* `yes_sk`: under the Skolem reading, each decoded conclusion is entailed by
  `RLTheory D` and FO(G1), as a ground atom (blank nodes are constants);
* `yes_ex`: under the existential reading, FO(G1 ++ conclusions) is
  entailed, with the blank nodes of G1 and of the conclusions bound by the
  same quantifiers;
* `yes_fo`: FO(G2) is entailed under both readings of FO(G1);
* `yes_verdict`: with `G1 = RDF(O1)`, `G2 = RDF(O2)` and `PR1CorrectedHyp`,
  O1 entails O2 under the Direct Semantics (soundness half,
  `Sound.pr1_sound`).

**Inconsistent.** `refuteCheck` runs `OOCert.checkRefutationFast`; an
accepted refutation over `RDF(O1)` makes `RLTheory D` and FO(RDF(O1))
unsatisfiable (`refute_fo`), and `inconsistent_sound` turns that into
`¬ Consistent D O1` with the O1 half of the soundness hypotheses.

**Consistent.** `consCheck` is the closure check of `Closure.lean` without
O2: an accepted closure is a Herbrand model of `RLTheoryOn D (RDF O1)` and
FO(RDF(O1)) in which no false-headed rule fires, so by
`Complete.inconsistent_complete` O1 is consistent (`cons_verdict`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full

/-- Blank nodes sent by `θ`. -/
def substN (θ : BNode → Node) : Node → Node
  | .bnode b => θ b
  | n => n

def substT (θ : BNode → Node) (t : Full.Triple) : Full.Triple :=
  ⟨substN θ t.s, substN θ t.p, substN θ t.o⟩

theorem nodeVal_subst (M : Structure) (β : BNode → M.D) (θ : BNode → Node) :
    ∀ n, M.nodeVal (fun b => M.nodeVal β (θ b)) n = M.nodeVal β (substN θ n)
  | .bnode _ => rfl
  | .iri _ => rfl
  | .lit _ => rfl

/-- OOCert accepts, nothing is refused, and every asserted triple decodes to
a triple of `G1`. -/
def certCheck (τ : OOCert.Term → Node) (G1 : Graph) (A : List OOCert.Triple)
    (steps : List OOCert.Step) : Bool :=
  let g1 := Std.HashSet.ofList G1
  OOCert.checkCert A steps && steps.all armOK && A.all (fun t => g1.contains (decT τ t))

/-- The yes-side check: `certCheck`, and every triple of `G2` under `θ` is in
`G1` or is a decoded conclusion. -/
def yesCheck (τ : OOCert.Term → Node) (θ : BNode → Node) (G1 G2 : Graph)
    (A : List OOCert.Triple) (steps : List OOCert.Step) : Bool :=
  let g1 := Std.HashSet.ofList G1
  let der := Std.HashSet.ofList (steps.map fun st => decT τ st.conclusion)
  certCheck τ G1 A steps &&
  G2.all (fun t => g1.contains (substT θ t) || der.contains (substT θ t))

theorem mem_of_contains_ofList {l : Graph} {t : Full.Triple}
    (h : (Std.HashSet.ofList l).contains t = true) : t ∈ l := by
  rw [Std.HashSet.contains_ofList] at h; exact List.contains_iff_mem.1 h

/-- In a structure satisfying Tables 4 to 9 (prp-key aside) in which `G1` holds under `β`,
every decoded conclusion holds under `β`. -/
theorem cert_holds {D : DatatypeMap} {M : Structure} (hT : TablesK D M)
    {τ : OOCert.Term → Node} (hτ : VocOK τ) {β : BNode → M.D} {G1 : Graph}
    (hG1 : M.GraphHolds β G1) {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : certCheck τ G1 A steps = true) :
    ∀ st ∈ steps, M.GraphHolds β [decT τ st.conclusion] := by
  simp only [certCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, ha⟩, hA⟩ := h
  have := cert_sound hT (voc_nodeVal hτ M β) (fun t ht => hG1 _ (mem_of_contains_ofList (hA t ht)))
    hc (List.all_eq_true.2 ha)
  intro st hst t ht
  rw [List.mem_singleton] at ht
  subst ht
  exact this st hst

/-- `G2` holds under `θ` followed by `β`. -/
theorem yes_holds {D : DatatypeMap} {M : Structure} (hT : TablesK D M)
    {τ : OOCert.Term → Node} (hτ : VocOK τ) {β : BNode → M.D} {G1 G2 : Graph}
    (hG1 : M.GraphHolds β G1) {θ : BNode → Node} {A : List OOCert.Triple}
    {steps : List OOCert.Step} (h : yesCheck τ θ G1 G2 A steps = true) :
    M.GraphHolds (fun b => M.nodeVal β (θ b)) G2 := by
  simp only [yesCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hc, h2⟩ := h
  have hd := cert_holds hT hτ hG1 hc
  intro t ht
  rw [nodeVal_subst, nodeVal_subst, nodeVal_subst]
  rcases Bool.or_eq_true_iff.1 (h2 t ht) with h | h
  · exact hG1 _ (mem_of_contains_ofList h)
  · obtain ⟨st, hst, he⟩ := List.mem_map.1 (mem_of_contains_ofList h)
    have := hd st hst _ (List.mem_singleton_self _)
    rw [he] at this
    exact this

/-- The tables hold in every model of `RLTheory D`, and `G1` holds under some
`β` in every model of FO(G1), under either reading. -/
theorem tables_and_graph {D : DatatypeMap} {rd : Reading} {G1 : Graph} {M : Structure}
    {ρ : Var → M.D} (hΓ : ∀ ψ, ((RLTheory D).add (rd.FO G1)) ψ → ψ.sat M ρ) :
    Pinned.Rules.Tables D M ∧ ∃ β, M.GraphHolds β G1 := by
  refine ⟨(Pinned.Rules.models_RLTheory_iff D M ρ).1 (fun φ hφ => hΓ φ (Or.inr hφ)), ?_⟩
  have hF := hΓ _ (Or.inl rfl)
  cases rd
  · exact sat_FOex.1 hF
  · exact ⟨_, sat_FOsk.1 hF⟩

/-- **Yes, per triple, Skolem reading.** Each decoded conclusion, its blank
nodes read as constants, is entailed by `RLTheory D` and FO(G1). -/
theorem yes_sk (D : DatatypeMap) {τ : OOCert.Term → Node} (hτ : VocOK τ) {G1 : Graph}
    {A : List OOCert.Triple} {steps : List OOCert.Step} (h : certCheck τ G1 A steps = true) :
    ∀ st ∈ steps, FOEntails ((RLTheory D).add (FOsk G1)) (FOsk [decT τ st.conclusion]) := by
  intro st hst M ρ hΓ
  have hT := (tables_and_graph (rd := .skolem) hΓ).1
  have hG := sat_FOsk.1 (hΓ _ (Or.inl rfl))
  exact sat_FOsk.2 (cert_holds (.of_tables hT) hτ hG h st hst)

/-- **Yes, existential reading.** FO(G1 ++ the decoded conclusions) is
entailed by `RLTheory D` and FO(G1): the blank nodes of the conclusions are
those of G1, under the same quantifiers. -/
theorem yes_ex (D : DatatypeMap) {τ : OOCert.Term → Node} (hτ : VocOK τ) {G1 : Graph}
    {A : List OOCert.Triple} {steps : List OOCert.Step} (h : certCheck τ G1 A steps = true) :
    FOEntails ((RLTheory D).add (FOex G1))
      (FOex (G1 ++ steps.map fun st => decT τ st.conclusion)) := by
  intro M ρ hΓ
  obtain ⟨hT, β, hβ⟩ := tables_and_graph (rd := .existential) hΓ
  refine sat_FOex.2 ⟨β, fun t ht => ?_⟩
  rcases List.mem_append.1 ht with ht | ht
  · exact hβ t ht
  · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 ht
    exact cert_holds (.of_tables hT) hτ hβ h st hst _ (List.mem_singleton_self _)

/-- **Yes, for G2**, under both readings of FO(G1). -/
theorem yes_fo (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {θ : BNode → Node} {G1 G2 : Graph} {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck τ θ G1 G2 A steps = true) :
    FOEntails ((RLTheory D).add (rd.FO G1)) (FOex G2) := by
  intro M ρ hΓ
  obtain ⟨hT, β, hβ⟩ := tables_and_graph hΓ
  exact sat_FOex.2 ⟨_, yes_holds (.of_tables hT) hτ hβ h⟩

/-- **The yes side for PR1.** An accepted certificate over `RDF(O1)` that
covers `RDF(O2)` certifies that O1 entails O2 under the Direct Semantics, for
every datatype map that meets the corrected hypotheses. -/
theorem yes_verdict (D : DatatypeMap) (O1 O2 : Ontology) (hH : PR1CorrectedHyp D O1 O2)
    {τ : OOCert.Term → Node} (hτ : VocOK τ) {θ : BNode → Node} {A : List OOCert.Triple}
    {steps : List OOCert.Step} (h : yesCheck τ θ (RDF O1) (RDF O2) A steps = true) :
    DEntails D O1 O2 :=
  Sound.pr1_sound D .existential O1 O2 ⟨hH.toPR1RepairedHyp, hH.reserved1, hH.cards⟩
    (yes_fo D .existential hτ h)

/-! ## Inconsistency -/

/-- OOCert's refutation checker accepts, no prefix step is refused, and
every asserted triple decodes to a triple of `G1`. -/
def refuteCheck (τ : OOCert.Term → Node) (G1 : Graph) (A : List OOCert.Triple)
    (r : OOCert.Refutation) : Bool :=
  let g1 := Std.HashSet.ofList G1
  OOCert.checkRefutationFast A r && r.steps.all armOK && A.all (fun t => g1.contains (decT τ t))

/-- An accepted refutation makes `RLTheory D` and FO(G1) unsatisfiable,
under both readings. -/
theorem refute_fo (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {G1 : Graph} {A : List OOCert.Triple} {r : OOCert.Refutation}
    (h : refuteCheck τ G1 A r = true) : FOEntails ((RLTheory D).add (rd.FO G1)) .falsum := by
  intro M ρ hΓ
  obtain ⟨hT, β, hβ⟩ := tables_and_graph hΓ
  simp only [refuteCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, ha⟩, hA⟩ := h
  exact refutation_sound (TablesK.of_tables hT) (voc_nodeVal hτ M β)
    (fun t ht => hβ _ (mem_of_contains_ofList (hA t ht))) hc (List.all_eq_true.2 ha)

/-- The hypotheses on O1 alone that the inconsistency and consistency
verdicts need: those of `PR1CorrectedHyp` that mention O1 and the map. -/
structure O1Hyp (D : DatatypeMap) (O1 : Ontology) : Prop where
  rl1 : O1.InRL
  map1 : O1.OverMap D
  pun1 : O1.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  imports1 : O1.NoImports
  anon1 : O1.AnonFree
  noQDMax1 : O1.NoQualifiedDataMax
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

theorem O1Hyp.of_corrected {D : DatatypeMap} {O1 O2 : Ontology} (h : PR1CorrectedHyp D O1 O2) :
    O1Hyp D O1 :=
  ⟨h.rl1, h.map1, h.pun1, h.noAnn1, h.imports1, h.anon1, h.noQDMax1, h.fresh1, h.reserved1,
    h.cards⟩

/-- **The soundness half for inconsistency.** If the rules and FO(RDF(O1))
entail `false`, O1 is inconsistent. The structure built from a model of O1
(`Sound.model`) satisfies the rules and FO(RDF(O1)). -/
theorem inconsistent_sound (D : DatatypeMap) (rd : Reading) (O1 : Ontology) (h : O1Hyp D O1) :
    FOEntails ((RLTheory D).add (rd.FO (RDF O1))) .falsum → ¬ Consistent D O1 := by
  intro hfo ⟨I, f, hf⟩
  let c : Sound.Ctx := ⟨D, O1, I.reinterp f, (I.reinterp f).named, (I.reinterp f).named_ok⟩
  have hG : Sound.GHyp c :=
    { o := ⟨h.pun1, h.reserved1, h.rl1.2.1.2.1, h.map1.1⟩, sat := hf, rl := h.rl1,
      noAnn := h.noAnn1, anon := fun x hx => by rw [h.anon1] at hx; cases hx }
  let ρ : Var → Sound.E c := fun _ => .junk
  exact hfo (Sound.model c (Sound.β c)) ρ (fun ψ hψ => by
    rcases hψ with rfl | hψ
    · exact Sound.FO_holds hG rd ρ
    · exact Sound.models_RLTheory h.cards (fun _ h => h) ρ ψ hψ)

/-- **The inconsistency verdict.** An accepted refutation over `RDF(O1)`
certifies that O1 is inconsistent. -/
theorem inconsistent_verdict (D : DatatypeMap) (O1 : Ontology) (hH : O1Hyp D O1)
    {τ : OOCert.Term → Node} (hτ : VocOK τ) {A : List OOCert.Triple} {r : OOCert.Refutation}
    (h : refuteCheck τ (RDF O1) A r = true) : ¬ Consistent D O1 :=
  inconsistent_sound D .existential O1 hH (refute_fo D .existential hτ h)

/-! ## Consistency -/

/-- The closure check without O2: `C` is closed under every rule of
`RLTheoryOn D G1`, no false-headed rule fires, and `C ⊇ G1`. -/
def consCheck (tab : LitTable) (G1 C : Graph) : Bool :=
  let I := Idx.build C
  I.check && structCheck I && dtCheck tab I.mem G1.lits && G1.all I.mem

theorem consCheck_sound (D : DatatypeMap) (rd : Reading) {tab : LitTable} (hag : tab.Agrees D)
    {G1 C : Graph} (h : consCheck tab G1 C = true) :
    ¬ FOEntails ((RLTheoryOn D G1).add (rd.FO G1)) .falsum := by
  simp only [consCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hok, hs⟩, hdt⟩, h1⟩ := h
  intro hent
  let M := herb (Idx.build C).mem
  let ρ : Var → M.D := fun _ => .iri (.user "")
  have hG1 : (FOsk G1).sat M ρ := by
    rw [sat_FOsk]
    intro u hu
    show (Idx.build C).mem ⟨_, _, _⟩ = true
    rw [nodeVal_herb, nodeVal_herb, nodeVal_herb]
    exact h1 u hu
  exact hent M ρ (by
    intro ψ hψ
    rcases hψ with rfl | ⟨nm, r, hr, rfl⟩
    · cases rd
      · exact FOsk_imp_FOex M ρ hG1
      · exact hG1
    · exact (Rule.sat_toFormula r M ρ).2 (closure_model hag hok hs hdt hr))

/-- **The consistency verdict.** An accepted closure of `RDF(O1)` certifies
that O1 is consistent, for every datatype map that agrees with the table
(completeness half, `Complete.inconsistent_complete`). -/
theorem cons_verdict (D : DatatypeMap) (O1 : Ontology) (hH : O1Hyp D O1) {tab : LitTable}
    (hag : tab.Agrees D) {C : Graph} (h : consCheck tab (RDF O1) C = true) : Consistent D O1 :=
  Classical.byContradiction fun hinc =>
    consCheck_sound D .existential hag h
      (Complete.inconsistent_complete D .existential O1
        ⟨hH.rl1, hH.map1, hH.noQDMax1, hH.fresh1⟩ hinc)

/-- **The no side for PR1, corrected.** `no_verdict` with
`PR1CorrectedHyp`. -/
theorem no_corrected (D : DatatypeMap) (O1 O2 : Ontology) (hH : PR1CorrectedHyp D O1 O2)
    {tab : LitTable} (hag : tab.Agrees D) {C : Graph}
    (h : noCheck tab (RDF O1) (RDF O2) C = true) : ¬ DEntails D O1 O2 :=
  no_verdict (H := PR1CorrectedHyp) (fun _ _ _ h => ⟨h.toPR1RepairedHyp, h.fresh1⟩) D O1 O2 hH
    hag h

end Bridge
end OwlRlPr1
