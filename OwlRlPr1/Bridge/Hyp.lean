import OwlRlPr1.Bridge.Yes

/-!
# Deciding the hypotheses, and the verdicts for a literal table

The hypotheses of the corrected theorem split in two. Those about O1 and O2
alone are decided by their `Decidable` instances. Those about the datatype
map (`OverMap`, `FreshDatatypes`, `SeparatesCards`) are decided from the
literal table: every literal of the ontology must have a value class in the
table, every datatype must be `rdfs:Literal`, in NDT by the table, or defined
in the ontology, and every defined datatype must be outside NDT by the table.
`hypCheck_sound` gives `PR1CorrectedHyp D O1 O2` for every map `D` that
agrees with the table, and `o1Check_sound` gives `O1Hyp D O1`.

The verdict theorems `*_tab` state each verdict for every datatype map that
agrees with the table. Each is what the executable `pr1-cert` reports.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full

namespace LitTable
variable (tab : LitTable)

/-- `OverMap`, decided from the table. -/
def mapOK (O : Ontology) : Bool :=
  O.lits.all (fun lt => match tab.cls? lt with | some (some _) => true | _ => false) &&
  O.datatypes.all (fun DT => DT == V.rdfsLiteral || tab.ndt? DT == some true ||
    O.definedDatatypes.contains DT)

/-- `FreshDatatypes`, decided from the table. -/
def freshOK (O : Ontology) : Bool :=
  O.definedDatatypes.all (fun DT => tab.ndt? DT == some false && DT != V.rdfsLiteral &&
    !owl2DatatypeMapIRIs.contains DT)

variable {tab} {D : DatatypeMap}

theorem mapOK_sound (hag : tab.Agrees D) {O : Ontology} (h : tab.mapOK O = true) : O.OverMap D := by
  simp only [mapOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun lt hlt => ?_, fun DT hDT => ?_⟩
  · have := h.1 lt hlt
    split at this
    · rename_i k hk
      obtain ⟨v, hv⟩ := value_some hag hk
      simp [DatatypeMap.InVLT, hv]
    · simp at this
  · have := h.2 DT hDT
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (ndt_eq hag h2))
    · exact Or.inr (Or.inr h3)

theorem freshOK_sound (hag : tab.Agrees D) {O : Ontology} (h : tab.freshOK O = true) :
    O.FreshDatatypes D := by
  simp only [freshOK, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  intro DT hDT
  obtain ⟨⟨h1, h2⟩, h3⟩ := h DT hDT
  refine ⟨ndt_eq hag h1, h2, fun hm => ?_⟩
  have : owl2DatatypeMapIRIs.contains DT = true := List.contains_iff_mem.2 hm
  rw [h3] at this; cases this

end LitTable

/-- The corrected hypotheses, decided: the `Decidable` instances for the
conditions on O1 and O2, the table for those on the map. -/
def hypCheck (tab : LitTable) (O1 O2 : Ontology) : Bool :=
  decide O1.InRL && decide O2.InRL && tab.mapOK O1 && tab.mapOK O2 &&
  decide O1.NoPunning && decide O2.NoPunning && decide O1.NoAnnotationPropertyAxioms &&
  decide O1.NoImports && decide O2.NoImports && decide O1.AnonFree &&
  decide O1.NoQualifiedDataMax && decide O2.RepairedO2 && tab.freshOK O1 &&
  decide O1.ReservedOK && tab.separates

theorem hypCheck_sound {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D) {O1 O2 : Ontology}
    (h : hypCheck tab O1 O2 = true) : PR1CorrectedHyp D O1 O2 := by
  simp only [hypCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rl1, rl2⟩, m1⟩, m2⟩, p1⟩, p2⟩, na⟩, i1⟩, i2⟩, a1⟩, q1⟩, o2⟩, f1⟩, r1⟩, s⟩ := h
  exact { rl1, rl2, map1 := LitTable.mapOK_sound hag m1, map2 := LitTable.mapOK_sound hag m2,
          pun1 := p1, pun2 := p2, noAnn1 := na, imports1 := i1, imports2 := i2, anon1 := a1,
          noQDMax1 := q1, o2, fresh1 := LitTable.freshOK_sound hag f1, reserved1 := r1,
          cards := LitTable.separatesCards hag s }

/-- The hypotheses on O1 alone, decided. -/
def o1Check (tab : LitTable) (O1 : Ontology) : Bool :=
  decide O1.InRL && tab.mapOK O1 && decide O1.NoPunning &&
  decide O1.NoAnnotationPropertyAxioms && decide O1.NoImports && decide O1.AnonFree &&
  decide O1.NoQualifiedDataMax && tab.freshOK O1 && decide O1.ReservedOK && tab.separates

theorem o1Check_sound {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D) {O1 : Ontology}
    (h : o1Check tab O1 = true) : O1Hyp D O1 := by
  simp only [o1Check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rl1, m1⟩, p1⟩, na⟩, i1⟩, a1⟩, q1⟩, f1⟩, r1⟩, s⟩ := h
  exact ⟨rl1, LitTable.mapOK_sound hag m1, p1, na, i1, a1, q1, LitTable.freshOK_sound hag f1, r1,
    LitTable.separatesCards hag s⟩

/-! ## The four verdicts, for every datatype map that agrees with the table -/

/-- **certified-entailed.** -/
theorem entailed_tab (tab : LitTable) (O1 O2 : Ontology) (hh : hypCheck tab O1 O2 = true)
    (lk : String → Option Node) {θ : BNode → Node} {A : List OOCert.Triple}
    {steps : List OOCert.Step} (h : yesCheck (decode lk) θ (RDF O1) (RDF O2) A steps = true) :
    ∀ D : DatatypeMap, tab.Agrees D → DEntails D O1 O2 :=
  fun D hag => yes_verdict D O1 O2 (hypCheck_sound hag hh) (decode_voc lk) h

/-- **certified-not-entailed.** -/
theorem not_entailed_tab (tab : LitTable) (O1 O2 : Ontology) (hh : hypCheck tab O1 O2 = true)
    {C : Graph} (h : noCheck tab (RDF O1) (RDF O2) C = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ DEntails D O1 O2 :=
  fun D hag => no_corrected D O1 O2 (hypCheck_sound hag hh) hag h

/-- **certified-inconsistent.** -/
theorem inconsistent_tab (tab : LitTable) (O1 : Ontology) (hh : o1Check tab O1 = true)
    (lk : String → Option Node) {A : List OOCert.Triple} {r : OOCert.Refutation}
    (h : refuteCheck (decode lk) (RDF O1) A r = true) :
    ∀ D : DatatypeMap, tab.Agrees D → ¬ Consistent D O1 :=
  fun D hag => inconsistent_verdict D O1 (o1Check_sound hag hh) (decode_voc lk) h

/-- **certified-consistent.** -/
theorem consistent_tab (tab : LitTable) (O1 : Ontology) (hh : o1Check tab O1 = true)
    {C : Graph} (h : consCheck tab (RDF O1) C = true) :
    ∀ D : DatatypeMap, tab.Agrees D → Consistent D O1 :=
  fun D hag => cons_verdict D O1 (o1Check_sound hag hh) hag h

end Bridge
end OwlRlPr1
