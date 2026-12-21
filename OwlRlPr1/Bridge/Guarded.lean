import OwlRlPr1.Bridge.Hyp
import OwlRlPr1.Full.Corrected.Theorem

/-!
# The guarded route for the yes and inconsistency sides

OOCert has no prp-key arm (the table in `Bridge/Arms.lean`), so every step
it accepts is an instance of a rule of `RLTheoryGuarded D` as much as of
`RLTheory D`: the two theories differ only in prp-key. The arms need Tables
4 to 9 without prp-key (`TablesK`), and those hold in every model of
`RLTheoryGuarded D` (`TablesK.of_guarded`). So an accepted certificate also
gives FOEntails over the guarded theory (`yes_fo_guarded`), and with
`Sound.pr1Guarded_sound`, the soundness half of `pr1CorrectedGuarded`, it
certifies entailment for an O1 with anonymous individuals
(`entailed_guarded_tab`) under `PR1CorrectedGuardedHyp`: O1 declares its
named individuals instead of having no anonymous ones. The same holds for
refutations (`inconsistent_guarded_tab`).

The no and consistency sides have no guarded variant here: their closure
check is against `RLTheoryOn`, and the completeness half they need,
`Complete.pr1Repaired2_complete_on`, is the unguarded one, which needs
`O1.AnonFree`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge
open Full

/-- Tables 4 to 9 without prp-key from the rules other than prp-key. -/
theorem tablesK_of_holds {D : DatatypeMap} {M : Structure}
    (h : ∀ nm : RuleName, nm ≠ .prpKey → ∀ r : Rule, nm.Inst D r → r.Holds M) : TablesK D M :=
  ⟨
    ⟨h .eqRef (by decide) _ rfl,
     h .eqSym (by decide) _ rfl,
     h .eqTrans (by decide) _ rfl,
     h .eqRepS (by decide) _ rfl,
     h .eqRepP (by decide) _ rfl,
     h .eqRepO (by decide) _ rfl,
     h .eqDiff1 (by decide) _ rfl,
     fun n i j hi hij hjn => h .eqDiff2 (by decide) _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     fun n i j hi hij hjn => h .eqDiff3 (by decide) _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩, 
    ⟨fun ap hap => h .prpAp (by decide) _ ⟨ap, hap, rfl⟩,
     h .prpDom (by decide) _ rfl,
     h .prpRng (by decide) _ rfl,
     h .prpFp (by decide) _ rfl,
     h .prpIfp (by decide) _ rfl,
     h .prpIrp (by decide) _ rfl,
     h .prpSymp (by decide) _ rfl,
     h .prpAsyp (by decide) _ rfl,
     h .prpTrp (by decide) _ rfl,
     h .prpSpo1 (by decide) _ rfl,
     fun n hn => h .prpSpo2 (by decide) _ ⟨n, hn, rfl⟩,
     h .prpEqp1 (by decide) _ rfl,
     h .prpEqp2 (by decide) _ rfl,
     h .prpPdw (by decide) _ rfl,
     fun n i j hi hij hjn => h .prpAdp (by decide) _ ⟨n, i, j, hi, hij, hjn, rfl⟩,
     h .prpInv1 (by decide) _ rfl,
     h .prpInv2 (by decide) _ rfl,
     h .prpNpa1 (by decide) _ rfl,
     h .prpNpa2 (by decide) _ rfl⟩, 
    ⟨h .clsThing (by decide) _ rfl,
     h .clsNothing1 (by decide) _ rfl,
     h .clsNothing2 (by decide) _ rfl,
     fun n hn => h .clsInt1 (by decide) _ ⟨n, hn, rfl⟩,
     fun n hn => h .clsInt2 (by decide) _ ⟨n, hn, rfl⟩,
     fun n i hi hin => h .clsUni (by decide) _ ⟨n, i, hi, hin, rfl⟩,
     h .clsCom (by decide) _ rfl,
     h .clsSvf1 (by decide) _ rfl,
     h .clsSvf2 (by decide) _ rfl,
     h .clsAvf (by decide) _ rfl,
     h .clsHv1 (by decide) _ rfl,
     h .clsHv2 (by decide) _ rfl,
     h .clsMaxc1 (by decide) _ rfl,
     h .clsMaxc2 (by decide) _ rfl,
     h .clsMaxqc1 (by decide) _ rfl,
     h .clsMaxqc2 (by decide) _ rfl,
     h .clsMaxqc3 (by decide) _ rfl,
     h .clsMaxqc4 (by decide) _ rfl,
     fun n hn => h .clsOo (by decide) _ ⟨n, hn, rfl⟩⟩, 
    ⟨h .caxSco (by decide) _ rfl,
     h .caxEqc1 (by decide) _ rfl,
     h .caxEqc2 (by decide) _ rfl,
     h .caxDw (by decide) _ rfl,
     fun n i j hi hij hjn => h .caxAdc (by decide) _ ⟨n, i, j, hi, hij, hjn, rfl⟩⟩, 
    ⟨fun dt hdt => h .dtType1 (by decide) _ ⟨dt, hdt, rfl⟩,
     fun lt dt v h1 h2 h3 => h .dtType2 (by decide) _ ⟨lt, dt, v, h1, h2, h3, rfl⟩,
     fun lt₁ lt₂ v h1 h2 => h .dtEq (by decide) _ ⟨lt₁, lt₂, v, h1, h2, rfl⟩,
     fun lt₁ lt₂ v₁ v₂ h1 h2 h3 => h .dtDiff (by decide) _ ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩,
     fun lt dt v h1 h2 h3 => h .dtNotType (by decide) _ ⟨lt, dt, v, h1, h2, h3, rfl⟩⟩, 
    ⟨h .scmCls (by decide) _ rfl,
     h .scmSco (by decide) _ rfl,
     h .scmEqc1 (by decide) _ rfl,
     h .scmEqc2 (by decide) _ rfl,
     h .scmOp (by decide) _ rfl,
     h .scmDp (by decide) _ rfl,
     h .scmSpo (by decide) _ rfl,
     h .scmEqp1 (by decide) _ rfl,
     h .scmEqp2 (by decide) _ rfl,
     h .scmDom1 (by decide) _ rfl,
     h .scmDom2 (by decide) _ rfl,
     h .scmRng1 (by decide) _ rfl,
     h .scmRng2 (by decide) _ rfl,
     h .scmHv (by decide) _ rfl,
     h .scmSvf1 (by decide) _ rfl,
     h .scmSvf2 (by decide) _ rfl,
     h .scmAvf1 (by decide) _ rfl,
     h .scmAvf2 (by decide) _ rfl,
     fun n hn => h .scmInt (by decide) _ ⟨n, hn, rfl⟩,
     fun n hn => h .scmUni (by decide) _ ⟨n, hn, rfl⟩⟩⟩

/-- Tables 4 to 9 without prp-key hold in every model of `RLTheoryGuarded D`. -/
theorem TablesK.of_guarded {D : DatatypeMap} {M : Structure} {ρ : Var → M.D}
    (h : ∀ φ, RLTheoryGuarded D φ → φ.sat M ρ) : TablesK D M :=
  tablesK_of_holds fun nm hne r hr =>
    (Rule.sat_toFormula r M ρ).1 (h _ (Or.inl ⟨nm, r, hne, hr, rfl⟩))

theorem tablesK_and_graph {D : DatatypeMap} {rd : Reading} {G1 : Graph} {M : Structure}
    {ρ : Var → M.D} (hΓ : ∀ ψ, ((RLTheoryGuarded D).add (rd.FO G1)) ψ → ψ.sat M ρ) :
    TablesK D M ∧ ∃ β, M.GraphHolds β G1 := by
  refine ⟨TablesK.of_guarded (fun φ hφ => hΓ φ (Or.inr hφ)), ?_⟩
  have hF := hΓ _ (Or.inl rfl)
  cases rd
  · exact sat_FOex.1 hF
  · exact ⟨_, sat_FOsk.1 hF⟩

/-- **Yes over the guarded theory**, under both readings of FO(G1). -/
theorem yes_fo_guarded (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {θ : BNode → Node} {G1 G2 : Graph} {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck τ θ G1 G2 A steps = true) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO G1)) (FOex G2) := by
  intro M ρ hΓ
  obtain ⟨hT, β, hβ⟩ := tablesK_and_graph hΓ
  exact sat_FOex.2 ⟨_, yes_holds hT hτ hβ h⟩

/-- **The yes side for the guarded variant of repair (a).** -/
theorem yes_verdict_guarded (D : DatatypeMap) (O1 O2 : Ontology)
    (hH : PR1CorrectedGuardedHyp D O1 O2) {τ : OOCert.Term → Node} (hτ : VocOK τ)
    {θ : BNode → Node} {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck τ θ (RDF O1) (RDF O2) A steps = true) : DEntails D O1 O2 :=
  Sound.pr1Guarded_sound D .existential O1 O2 ⟨hH.toPR1RepairedGuardedHyp, hH.reserved1, hH.cards⟩
    (yes_fo_guarded D .existential hτ h)

/-- An accepted refutation makes `RLTheoryGuarded D` and FO(G1)
unsatisfiable, under both readings. -/
theorem refute_fo_guarded (D : DatatypeMap) (rd : Reading) {τ : OOCert.Term → Node}
    (hτ : VocOK τ) {G1 : Graph} {A : List OOCert.Triple} {r : OOCert.Refutation}
    (h : refuteCheck τ G1 A r = true) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO G1)) .falsum := by
  intro M ρ hΓ
  obtain ⟨hT, β, hβ⟩ := tablesK_and_graph hΓ
  simp only [refuteCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, ha⟩, hA⟩ := h
  exact refutation_sound hT (voc_nodeVal hτ M β)
    (fun t ht => hβ _ (mem_of_contains_ofList (hA t ht))) hc (List.all_eq_true.2 ha)

/-- The O1 half of `PR1CorrectedGuardedHyp`. -/
structure O1GuardedHyp (D : DatatypeMap) (O1 : Ontology) : Prop where
  rl1 : O1.InRL
  map1 : O1.OverMap D
  pun1 : O1.NoPunning
  noAnn1 : O1.NoAnnotationPropertyAxioms
  imports1 : O1.NoImports
  decl1 : O1.DeclaresIndividuals
  noQDMax1 : O1.NoQualifiedDataMax
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

/-- **The soundness half for inconsistency, guarded.** The structure built
from a model of O1 keeps every object, so anonymous individuals need no
condition, and it satisfies `RLTheoryGuarded D` (`Sound.models_RLTheoryGuarded`). -/
theorem inconsistent_sound_guarded (D : DatatypeMap) (rd : Reading) (O1 : Ontology)
    (h : O1GuardedHyp D O1) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1))) .falsum → ¬ Consistent D O1 := by
  intro hfo ⟨I, f, hf⟩
  let c : Sound.Ctx := ⟨D, O1, I.reinterp f, fun _ => True, fun _ => trivial⟩
  have hG : Sound.GHyp c :=
    { o := ⟨h.pun1, h.reserved1, h.rl1.2.1.2.1, h.map1.1⟩, sat := hf, rl := h.rl1,
      noAnn := h.noAnn1, anon := fun _ _ => trivial }
  let ρ : Var → Sound.E c := fun _ => .junk
  exact hfo (Sound.model c (Sound.β c)) ρ (fun ψ hψ => by
    rcases hψ with rfl | hψ
    · exact Sound.FO_holds hG rd ρ
    · exact Sound.models_RLTheoryGuarded h.cards ρ ψ hψ)

/-! ## Deciding the guarded hypotheses -/

/-- `PR1CorrectedGuardedHyp`, decided: `hypCheck` with `O1.AnonFree`
replaced by `O1.DeclaresIndividuals`. -/
def hypCheckGuarded (tab : LitTable) (O1 O2 : Ontology) : Bool :=
  decide O1.InRL && decide O2.InRL && tab.mapOK O1 && tab.mapOK O2 &&
  decide O1.NoPunning && decide O2.NoPunning && decide O1.NoAnnotationPropertyAxioms &&
  decide O1.NoImports && decide O2.NoImports && decide O1.DeclaresIndividuals &&
  decide O1.NoQualifiedDataMax && decide O2.RepairedO2 && tab.freshOK O1 &&
  decide O1.ReservedOK && tab.separates

theorem hypCheckGuarded_sound {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D)
    {O1 O2 : Ontology} (h : hypCheckGuarded tab O1 O2 = true) : PR1CorrectedGuardedHyp D O1 O2 := by
  simp only [hypCheckGuarded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rl1, rl2⟩, m1⟩, m2⟩, p1⟩, p2⟩, na⟩, i1⟩, i2⟩, d1⟩, q1⟩, o2⟩, f1⟩, r1⟩, s⟩ := h
  exact { rl1, rl2, map1 := LitTable.mapOK_sound hag m1, map2 := LitTable.mapOK_sound hag m2,
          pun1 := p1, pun2 := p2, noAnn1 := na, imports1 := i1, imports2 := i2, decl1 := d1,
          noQDMax1 := q1, o2, fresh1 := LitTable.freshOK_sound hag f1, reserved1 := r1,
          cards := LitTable.separatesCards hag s }

/-- The O1 half, decided. -/
def o1CheckGuarded (tab : LitTable) (O1 : Ontology) : Bool :=
  decide O1.InRL && tab.mapOK O1 && decide O1.NoPunning &&
  decide O1.NoAnnotationPropertyAxioms && decide O1.NoImports && decide O1.DeclaresIndividuals &&
  decide O1.NoQualifiedDataMax && tab.freshOK O1 && decide O1.ReservedOK && tab.separates

theorem o1CheckGuarded_sound {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D)
    {O1 : Ontology} (h : o1CheckGuarded tab O1 = true) : O1GuardedHyp D O1 := by
  simp only [o1CheckGuarded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rl1, m1⟩, p1⟩, na⟩, i1⟩, d1⟩, q1⟩, f1⟩, r1⟩, s⟩ := h
  exact ⟨rl1, LitTable.mapOK_sound hag m1, p1, na, i1, d1, q1, LitTable.freshOK_sound hag f1, r1,
    LitTable.separatesCards hag s⟩

/-- **certified-entailed, guarded variant of repair (a).** -/
theorem entailed_guarded_tab (tab : LitTable) (O1 O2 : Ontology)
    (hh : hypCheckGuarded tab O1 O2 = true) (lk : String → Option Node) {θ : BNode → Node}
    {A : List OOCert.Triple} {steps : List OOCert.Step}
    (h : yesCheck (decode lk) θ (RDF O1) (RDF O2) A steps = true) :
    ∀ D : DatatypeMap, tab.Agrees D → DEntails D O1 O2 :=
  fun D hag => yes_verdict_guarded D O1 O2 (hypCheckGuarded_sound hag hh) (decode_voc lk) h

/-- **certified-inconsistent, guarded variant of repair (a).** -/
theorem inconsistent_guarded_tab (tab : LitTable) (O1 : Ontology)
    (hh : o1CheckGuarded tab O1 = true) (lk : String → Option Node) {A : List OOCert.Triple}
    {r : OOCert.Refutation} (h : refuteCheck (decode lk) (RDF O1) A r = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ Consistent D O1 :=
  fun D hag => inconsistent_sound_guarded D .existential O1 (o1CheckGuarded_sound hag hh)
    (refute_fo_guarded D .existential (decode_voc lk) h)

end Bridge
end OwlRlPr1
