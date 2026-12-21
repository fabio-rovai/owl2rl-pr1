import OwlRlPr1.Full.Sound.Main
import OwlRlPr1.Full.Findings
import OwlRlPr1.Full.NonVacuity

/-!
# Gaps A and B: two gaps of the first formalisation that the soundness
proof found

Neither is a defect of the Recommendation. Each is a condition of the
specification that `Ontology.InRL` or `DatatypeMap` left out; without it the
soundness direction of `PR1Repaired` and both alternatives fails.

* Gap A (`gapA`), reserved IRIs used as entities. `Ontology.InRL` admits
  an O1 that declares `owl:sameAs` an object property and asserts
  `ObjectPropertyAssertion( owl:sameAs :a :b )`. Its triple is
  `:a owl:sameAs :b`, eq-rep-s copies `:a rdf:type :C` to `:b`, and the
  Direct Semantics reads `owl:sameAs` as an ordinary object property, so
  `ClassAssertion( :C :b )` is not entailed. Every hypothesis of
  `PR1Repaired` holds, for every datatype map, so `PR1Repaired`,
  `PR1RepairedDataRules` and `PR1RepairedGuarded` are false. OWL 2 DL
  forbids the ontology (Structural Spec §5.3: "IRIs from the reserved
  vocabulary other than owl:topObjectProperty and owl:bottomObjectProperty
  MUST NOT be used to identify object properties in an OWL 2 DL
  ontology"), so this is a gap in `InRL`, which omits §5.1-§5.6, and not a
  defect of the Recommendation. Repair: `Ontology.ReservedOK` on O1.
* Gap B (`gapB`), a datatype map that identifies the cardinality
  literals. `DatatypeMap` admits a map that contains
  xsd:nonNegativeInteger and gives "0" and "1" the same value. Then
  dt-eq derives `"1" owl:sameAs "0"`, eq-rep-o turns `owl:maxCardinality 1`
  into `owl:maxCardinality 0`, and cls-maxc1 makes a consistent O1 with
  `SubClassOf( :C ObjectMaxCardinality( 1 :p ) )` inconsistent under the
  rules. Direct Semantics §2.1 requires such a map to coincide with the OWL
  2 datatype map ("If, however, D contains a datatype DT from the OWL 2
  datatype map, then ... ( LV , DT )LS for each LV ∈ NLS(DT) ... are
  required to coincide with the definitions for DT in the OWL 2 datatype
  map"), so this too is a gap of the formalisation and not a defect of the
  Recommendation. Repair: `DatatypeMap.SeparatesCards`.

The last part shows the two new hypotheses ask for nothing beyond the
Recommendation. `reservedOK_iff_sec5` proves `Ontology.ReservedOK` equal to
the six reserved-vocabulary sentences of Structural Spec §5.1-§5.6, quoted
clause by clause in `Ontology.Sec5`. `DatatypeMap.CoincidesNNI` states the
§2.1 coincidence requirement for xsd:nonNegativeInteger, and
`CoincidesNNI.separatesCards` proves it implies `SeparatesCards`. `Dnni` is a
datatype map containing xsd:nonNegativeInteger that meets the requirement,
and `pr1Sound_hyp_Dnni` gives `PR1SoundHyp` for it with both sides of the
conclusion holding. `pr1Sound_hyp_onv` does the same for every datatype map
that separates the cardinalities.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound
namespace Gap

open Port

def C : IRI := .user "C"
def P : IRI := .user "p"
def a : IRI := .user "a"
def b : IRI := .user "b"

/-! ## Gap A: a reserved IRI as an object property -/

/-- O1r = { Declaration( Class( :C ) ) Declaration( ObjectProperty( owl:sameAs ) )
Declaration( NamedIndividual( :a ) ) Declaration( NamedIndividual( :b ) )
ClassAssertion( :C :a ) ObjectPropertyAssertion( owl:sameAs :a :b ) }. -/
def O1r : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.objectProperty (.owl "sameAs")),
    .declaration (.namedIndividual a), .declaration (.namedIndividual b),
    .classAssertion (.cls C) (.named a),
    .objectPropertyAssertion (.op (.owl "sameAs")) (.named a) (.named b) ]

/-- O2r = { Declaration( Class( :C ) ) ClassAssertion( :C :b ) }. -/
def O2r : Ontology := .ofAxioms [.declaration (.cls C), .classAssertion (.cls C) (.named b)]

theorem O1r_lits : O1r.lits = [] := by decide
theorem O1r_datatypes : O1r.datatypes = [] := by decide
theorem O2r_lits : O2r.lits = [] := by decide
theorem O2r_datatypes : O2r.datatypes = [] := by decide

theorem hyp_r (D : DatatypeMap) : PR1RepairedHyp D O1r O2r :=
  ⟨by decide, by decide, Findings.overMap_of_nil D O1r_lits O1r_datatypes,
    Findings.overMap_of_nil D O2r_lits O2r_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem dataHyp_r (D : DatatypeMap) : PR1RepairedDataHyp D O1r O2r :=
  ⟨by decide, by decide, Findings.overMap_of_nil D O1r_lits O1r_datatypes,
    Findings.overMap_of_nil D O2r_lits O2r_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide⟩

theorem guardedHyp_r (D : DatatypeMap) : PR1RepairedGuardedHyp D O1r O2r :=
  ⟨by decide, by decide, Findings.overMap_of_nil D O1r_lits O1r_datatypes,
    Findings.overMap_of_nil D O2r_lits O2r_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

/-- The hypothesis the witness violates. -/
theorem O1r_not_reservedOK : ¬ O1r.ReservedOK := by decide

/-- eq-rep-s derives `T(:b, rdf:type, :C)`. -/
theorem fo_entailed_r (Rs : Theory) (hE : Rs Rules.eqRepS.toFormula) :
    FOEntails (Rs.add (FOex (RDF O1r))) (FOex (RDF O2r)) := by
  intro M ρ hΓ
  obtain ⟨β, hG⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hS := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hE))
  have h1 := hG ⟨.iri a, R.owl "sameAs", .iri b⟩ (by decide)
  have h2 := hG ⟨.iri a, R.rdfType, .iri C⟩ (by decide)
  have hb := eqRepS_apply hS _ _ _ _ h1 h2
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  have key : ∀ t ∈ RDF O2r, t = ⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩ ∨
      t = ⟨.iri C, R.rdfType, R.owl "Class"⟩ ∨ t = ⟨.iri b, R.rdfType, .iri C⟩ := by decide
  rcases key t ht with rfl | rfl | rfl
  · exact hG _ (by decide)
  · exact hG _ (by decide)
  · exact hb

/-- A model of O1r in which `:b` is not an instance of `:C`: `owl:sameAs` is
an ordinary object property. -/
def Ir (D : DatatypeMap) : Interp D where
  Obj := Bool
  Extra := Unit
  obj_ne := ⟨true⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K o => K = V.owlThing ∨ (K = C ∧ o = true)
  op := fun Q o o' => Q = V.owlTopObjectProperty ∨ (Q = .owl "sameAs" ∧ o = true ∧ o' = false)
  dp := fun Q _ _ => Q = V.owlTopDataProperty
  ind := fun
    | .named i => decide (i = a)
    | .anon _ => false
  dtx := fun _ _ => False
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := fun _ => Or.inl rfl
  cls_nothing := by intro o h; simp [V.owlNothing, V.owlThing, C] at h
  op_top := fun _ _ => Or.inl rfl
  op_bot := by intro _ _ h; simp [V.owlBottomObjectProperty, V.owlTopObjectProperty] at h
  dp_top := fun _ _ => rfl
  dp_bot := by intro _ _ h; simp [V.owlBottomDataProperty, V.owlTopDataProperty] at h
  litDefault := fun _ => .inr ()

theorem Ir_model (D : DatatypeMap) : IsModel (Ir D) O1r := by
  refine ⟨fun _ => false, fun ax hax => ?_⟩
  simp only [O1r, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Ir, a]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ir, a, b]

theorem not_direct_entailed_r (D : DatatypeMap) : ¬ DEntails D O1r O2r := by
  intro h
  obtain ⟨g, hg⟩ := h (Ir D) (Ir_model D)
  have := hg (.classAssertion (.cls C) (.named b)) (by simp [O2r, Ontology.axs_ofAxioms])
  simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Ir, a, b, C, V.owlThing] at this

/-- Gap A: `PR1Repaired`, `PR1RepairedDataRules` and `PR1RepairedGuarded`
are false for every datatype map and both readings; the "if" direction
(soundness) fails. -/
theorem gapA (D : DatatypeMap) (rd : Reading) :
    ¬ PR1Repaired D rd ∧ ¬ PR1RepairedDataRules D rd ∧ ¬ PR1RepairedGuarded D rd := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact not_direct_entailed_r D ((h _ _ (hyp_r D)).2
      (reading_of_ex (fo_entailed_r _ (RLTheory.mem (nm := .eqRepS) rfl)) rd))
  · exact not_direct_entailed_r D ((h _ _ (dataHyp_r D)).2
      (reading_of_ex (fo_entailed_r _ (Or.inl (RLTheory.mem (nm := .eqRepS) rfl))) rd))
  · exact not_direct_entailed_r D ((h _ _ (guardedHyp_r D)).2
      (reading_of_ex (fo_entailed_r _ (Or.inl ⟨.eqRepS, _, by decide, rfl, rfl⟩)) rd))

/-! ## Gap B: a datatype map that identifies the cardinalities 0 and 1 -/

/-- A datatype map with xsd:nonNegativeInteger in NDT and a one-point value
space: every lexical form has the same value. -/
def D01 : DatatypeMap where
  Val := Unit
  ndt := fun i => i == V.xsdNonNegativeInteger
  vs := fun _ _ => True
  ls := fun DT _ => if DT = V.xsdNonNegativeInteger then some () else none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by
    intro DT LV v h
    by_cases hd : DT = V.xsdNonNegativeInteger
    · simp [hd]
    · simp [hd] at h
  ls_vs := fun _ _ _ _ => trivial
  nfs_ndt := by intro _ _ _ h; cases h
  fs_vs := by intro _ _ _ _ h; cases h
  val_vs := fun _ => ⟨V.xsdNonNegativeInteger, by decide, trivial⟩

/-- The hypothesis the witness violates. -/
theorem D01_not_separates : ¬ D01.SeparatesCards := fun h => h () rfl rfl

/-- O1c = { Declaration( Class( :C ) ) Declaration( ObjectProperty( :p ) )
Declaration( NamedIndividual( :a ) ) Declaration( NamedIndividual( :b ) )
SubClassOf( :C ObjectMaxCardinality( 1 :p ) ) ClassAssertion( :C :a )
ObjectPropertyAssertion( :p :a :b ) }. -/
def O1c : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.objectProperty P),
    .declaration (.namedIndividual a), .declaration (.namedIndividual b),
    .subClassOf (.cls C) (.objectMaxCardinality 1 (.op P)),
    .classAssertion (.cls C) (.named a),
    .objectPropertyAssertion (.op P) (.named a) (.named b) ]

/-- O2c = { ClassAssertion( owl:Nothing :a ) }. -/
def O2c : Ontology := .ofAxioms [.classAssertion (.cls V.owlNothing) (.named a)]

theorem O1c_lits : O1c.lits = [] := by decide
theorem O1c_datatypes : O1c.datatypes = [] := by decide
theorem O2c_lits : O2c.lits = [] := by decide
theorem O2c_datatypes : O2c.datatypes = [] := by decide

theorem hyp_c : PR1RepairedHyp D01 O1c O2c :=
  ⟨by decide, by decide, Findings.overMap_of_nil D01 O1c_lits O1c_datatypes,
    Findings.overMap_of_nil D01 O2c_lits O2c_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem dataHyp_c : PR1RepairedDataHyp D01 O1c O2c :=
  ⟨by decide, by decide, Findings.overMap_of_nil D01 O1c_lits O1c_datatypes,
    Findings.overMap_of_nil D01 O2c_lits O2c_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide⟩

theorem guardedHyp_c : PR1RepairedGuardedHyp D01 O1c O2c :=
  ⟨by decide, by decide, Findings.overMap_of_nil D01 O1c_lits O1c_datatypes,
    Findings.overMap_of_nil D01 O2c_lits O2c_datatypes, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, by decide⟩

theorem O1c_reservedOK : O1c.ReservedOK := by decide

section Apply
variable {M : Structure}

theorem dtEq_apply {lt₁ lt₂ : Literal} (h : (Rules.dtEq lt₁ lt₂).Holds M) :
    M.T (M.const (.lit lt₁)) (r M (.owl "sameAs")) (M.const (.lit lt₂)) :=
  h (fun _ => M.const (.lit lt₁)) (by simp [Rules.dtEq]) _ (List.mem_singleton_self _)

theorem clsMaxc1_apply (h : Rules.clsMaxc1.Holds M) (x p u y : M.D)
    (h1 : M.T x (r M (.owl "maxCardinality")) (M.const (nnInt 0)))
    (h2 : M.T x (r M (.owl "onProperty")) p) (h3 : M.T u (r M (.rdf "type")) x)
    (h4 : M.T u p y) : False := by
  let σ : Var → M.D := fun | .v "x" => x | .v "p" => p | .v "u" => u | .v "y" => y | _ => x
  exact h σ (by
    intro a ha
    simp only [Rules.clsMaxc1, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption)

end Apply

theorem nn_values (n : Nat) : D01.value ⟨toString n, V.xsdNonNegativeInteger⟩ = some () := by
  simp [DatatypeMap.value, D01]

/-- R ∪ FO(RDF(O1c)) is inconsistent for D01: dt-eq gives `"1" owl:sameAs
"0"`, eq-rep-o moves the cardinality to 0, cax-sco types `:a`, and cls-maxc1
fires on `T(:a, :p, :b)`. -/
theorem fo_inconsistent_c (Rs : Theory) (hS : Rs Rules.caxSco.toFormula)
    (hO : Rs Rules.eqRepO.toFormula) (hD : Rs (Rules.dtEq (nnLit 1) (nnLit 0)).toFormula)
    (hM : Rs Rules.clsMaxc1.toFormula) (φ : Formula) : FOEntails (Rs.add (FOex (RDF O1c))) φ := by
  intro M ρ hΓ
  exfalso
  obtain ⟨β, hG⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have rS := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hS))
  have rO := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hO))
  have rD := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hD))
  have rM := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hM))
  have h1 := hG ⟨.iri C, R.rdfsSubClassOf, .bnode (.gen [1, 4])⟩ (by decide)
  have h2 := hG ⟨.bnode (.gen [1, 4]), R.owl "onProperty", .iri P⟩ (by decide)
  have h3 := hG ⟨.bnode (.gen [1, 4]), R.owl "maxCardinality", nnInt 1⟩ (by decide)
  have h4 := hG ⟨.iri a, R.rdfType, .iri C⟩ (by decide)
  have h5 := hG ⟨.iri a, .iri P, .iri b⟩ (by decide)
  have ha := NonVacuity.caxSco_apply rS _ _ _ h1 h4
  have h10 := dtEq_apply rD
  have h0 := eqRepO_apply rO _ _ _ _ h10 h3
  exact clsMaxc1_apply rM _ _ _ _ h0 h2 ha h5

theorem fo_entailed_c (rd : Reading) (Rs : Theory) (hS : Rs Rules.caxSco.toFormula)
    (hO : Rs Rules.eqRepO.toFormula) (hD : Rs (Rules.dtEq (nnLit 1) (nnLit 0)).toFormula)
    (hM : Rs Rules.clsMaxc1.toFormula) : FOEntails (Rs.add (rd.FO (RDF O1c))) (FOex (RDF O2c)) :=
  reading_of_ex (fo_inconsistent_c Rs hS hO hD hM _) rd

/-- A model of O1c: `:a` has the single `:p`-successor `:b`. -/
def Ic : Interp D01 where
  Obj := Bool
  Extra := Unit
  obj_ne := ⟨true⟩
  dat_ne := ⟨.inr ()⟩
  cls := fun K o => K = V.owlThing ∨ (K = C ∧ o = true)
  op := fun Q o o' => Q = V.owlTopObjectProperty ∨ (Q = P ∧ o = true ∧ o' = false)
  dp := fun Q _ _ => Q = V.owlTopDataProperty
  ind := fun
    | .named i => decide (i = a)
    | .anon _ => false
  dtx := fun _ _ => False
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := fun _ => Or.inl rfl
  cls_nothing := by intro o h; simp [V.owlNothing, V.owlThing, C] at h
  op_top := fun _ _ => Or.inl rfl
  op_bot := by intro _ _ h; simp [V.owlBottomObjectProperty, V.owlTopObjectProperty, P] at h
  dp_top := fun _ _ => rfl
  dp_bot := by intro _ _ h; simp [V.owlBottomDataProperty, V.owlTopDataProperty] at h
  litDefault := fun _ => .inr ()

theorem atMost1_false {S : Bool → Prop} (h : ∀ y, S y → y = false) : AtMost 1 S := by
  intro l hl hS
  match l, hl, hS with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hl, hS =>
    have hx := h x (hS x (by simp))
    have hy := h y (hS y (by simp))
    simp [hx, hy] at hl

theorem Ic_model : IsModel Ic O1c := by
  refine ⟨fun _ => false, fun ax hax => ?_⟩
  simp only [O1c, Ontology.axs_ofAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · intro x _
    apply atMost1_false
    intro y hy
    simp only [Interp.ope, Interp.reinterp, Ic, P, V.owlTopObjectProperty] at hy
    rcases hy with hy | ⟨-, -, hy⟩
    · cases hy
    · exact hy
  · simp [Interp.sat, ClassExpr.ext, Interp.reinterp, Ic, a]
  · simp [Interp.sat, Interp.ope, Interp.reinterp, Ic, a, b]

theorem not_direct_entailed_c : ¬ DEntails D01 O1c O2c := by
  intro h
  obtain ⟨g, hg⟩ := h Ic Ic_model
  have := hg (.classAssertion (.cls V.owlNothing) (.named a)) (by simp [O2c, Ontology.axs_ofAxioms])
  simp only [Interp.sat, ClassExpr.ext] at this
  exact Ic.cls_nothing _ this

/-- Gap B: for the datatype map D01, `PR1Repaired`, `PR1RepairedDataRules`
and `PR1RepairedGuarded` are false under both readings; the "if"
direction (soundness) fails. O1c meets the reserved-vocabulary condition too, so
Gap B is independent of Gap A. -/
theorem gapB (rd : Reading) :
    ¬ PR1Repaired D01 rd ∧ ¬ PR1RepairedDataRules D01 rd ∧ ¬ PR1RepairedGuarded D01 rd := by
  have hD : (RuleName.dtEq).Inst D01 (Rules.dtEq (nnLit 1) (nnLit 0)) :=
    ⟨_, _, (), nn_values 1, nn_values 0, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact not_direct_entailed_c ((h _ _ hyp_c).2 (fo_entailed_c rd _
      (RLTheory.mem (nm := .caxSco) rfl) (RLTheory.mem (nm := .eqRepO) rfl)
      (RLTheory.mem hD) (RLTheory.mem (nm := .clsMaxc1) rfl)))
  · exact not_direct_entailed_c ((h _ _ dataHyp_c).2 (fo_entailed_c rd _
      (Or.inl (RLTheory.mem (nm := .caxSco) rfl)) (Or.inl (RLTheory.mem (nm := .eqRepO) rfl))
      (Or.inl (RLTheory.mem hD)) (Or.inl (RLTheory.mem (nm := .clsMaxc1) rfl))))
  · exact not_direct_entailed_c ((h _ _ guardedHyp_c).2 (fo_entailed_c rd _
      (Or.inl ⟨.caxSco, _, by decide, rfl, rfl⟩) (Or.inl ⟨.eqRepO, _, by decide, rfl, rfl⟩)
      (Or.inl ⟨.dtEq, _, by decide, hD, rfl⟩) (Or.inl ⟨.clsMaxc1, _, by decide, rfl, rfl⟩)))

/-! ## The new hypotheses are not vacuous -/

/-- A datatype map with no literal values meets the new condition. -/
def Dnil : DatatypeMap where
  Val := Unit
  ndt := fun i => i == V.xsdString
  vs := fun _ _ => True
  ls := fun _ _ => none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by intro _ _ _ h; cases h
  ls_vs := fun _ _ _ _ => trivial
  nfs_ndt := by intro _ _ _ h; cases h
  fs_vs := by intro _ _ _ _ h; cases h
  val_vs := fun _ => ⟨V.xsdString, by decide, trivial⟩

theorem Dnil_separates : Dnil.SeparatesCards := by
  intro v h; simp [DatatypeMap.value, Dnil] at h

/-- The non-vacuity instance of `Full/NonVacuity.lean` meets `PR1SoundHyp` for every datatype map that separates the cardinalities, and both
sides of the conclusion hold. -/
theorem pr1Sound_hyp_onv (D : DatatypeMap) (hD : D.SeparatesCards) (rd : Reading) :
    PR1SoundHyp D NonVacuity.Onv NonVacuity.O2nv ∧ DEntails D NonVacuity.Onv NonVacuity.O2nv ∧
    FOEntails ((RLTheory D).add (rd.FO (RDF NonVacuity.Onv))) (FOex (RDF NonVacuity.O2nv)) :=
  ⟨⟨NonVacuity.onv_repaired_hyp D, by decide, hD⟩, NonVacuity.onv_dentails D,
    NonVacuity.onv_fo D rd⟩

/-! ## The two conditions ask for nothing beyond the Recommendation -/

/-- Structural Spec §5.1-§5.6 (https://www.w3.org/TR/owl2-syntax/) for one
entity use, one clause per sentence; the reserved vocabulary is §2.4: "IRIs
with prefixes rdf:, rdfs:, xsd:, and owl: constitute the reserved vocabulary
of OWL 2" (`IRI.isReserved`).

* §5.1: "IRIs from the reserved vocabulary other than owl:Thing and
  owl:Nothing MUST NOT be used to identify classes in an OWL 2 DL ontology."
* §5.2: "An IRI used to identify a datatype in an OWL 2 DL ontology MUST be
  rdfs:Literal, or identify a datatype in the OWL 2 datatype map (see
  Section 4), or not be in the reserved vocabulary of OWL 2 (see Section
  2.4)."
* §5.3: "IRIs from the reserved vocabulary other than owl:topObjectProperty
  and owl:bottomObjectProperty MUST NOT be used to identify object
  properties in an OWL 2 DL ontology."
* §5.4: "IRIs from the reserved vocabulary other than owl:topDataProperty
  and owl:bottomDataProperty MUST NOT be used to identify data properties in
  an OWL 2 DL ontology."
* §5.5: "IRIs from the reserved vocabulary other than the ones listed above
  MUST NOT be used to identify annotation properties in an OWL 2 DL
  ontology", the ones listed being `builtinAnnotationProperties`.
* §5.6.1: "IRIs from the reserved vocabulary MUST NOT be used to identify
  named individuals in an OWL 2 DL ontology." -/
def Sec5Use : Use → Prop
  | (i, .cls) => i.isReserved = true → i = V.owlThing ∨ i = V.owlNothing
  | (i, .datatype) => i = V.rdfsLiteral ∨ i ∈ owl2DatatypeMapIRIs ∨ i.isReserved = false
  | (i, .objectProperty) =>
      i.isReserved = true → i = V.owlTopObjectProperty ∨ i = V.owlBottomObjectProperty
  | (i, .dataProperty) =>
      i.isReserved = true → i = V.owlTopDataProperty ∨ i = V.owlBottomDataProperty
  | (i, .annotationProperty) => i.isReserved = true → i ∈ builtinAnnotationProperties
  | (i, .individual) => i.isReserved = false

/-- §5.1-§5.6 for every entity use of O. -/
def Sec5 (O : Ontology) : Prop := ∀ u ∈ O.uses, Sec5Use u

/-- For one use, "reserved only if built in" (Structural Spec Table 5) is
exactly the §5 sentence for its entity type. -/
theorem reservedUse_iff (u : Use) :
    (u.1.isReserved = true → u ∈ builtinDecls) ↔ Sec5Use u := by
  obtain ⟨i, k⟩ := u
  cases k <;> cases hr : i.isReserved <;>
    simp [Sec5Use, builtinDecls, hr, List.mem_map, or_comm, or_left_comm]

/-- `Ontology.ReservedOK` is Structural Spec §5.1-§5.6. -/
theorem reservedOK_iff_sec5 (O : Ontology) : O.ReservedOK ↔ Sec5 O :=
  ⟨fun h u hu => (reservedUse_iff u).1 (h u hu), fun h u hu => (reservedUse_iff u).2 (h u hu)⟩

/-- A non-empty finite-length sequence of decimal digits (#x30-#x39), read
in base 10. -/
def xsdDigits (ds : List Char) : Option Nat :=
  if ds ≠ [] ∧ ds.all Char.isDigit = true then
    some (ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- The lexical space and lexical mapping of xsd:nonNegativeInteger, XML
Schema 1.1 Part 2 §3.4.20.1 (https://www.w3.org/TR/xmlschema11-2/), to which
Structural Spec §4.1 defers ("the definitions of the value space, the
lexical space, and the facet space are provided by XML Schema"):
"nonNegativeInteger has a lexical representation consisting of an optional
sign followed by a non-empty finite-length sequence of decimal digits
(#x30-#x39). If the sign is omitted, the positive sign ('+') is assumed. If
the sign is present, it must be "+" except for lexical forms denoting zero,
which may be preceded by a positive ('+') or a negative ('-') sign."
`none` means the string is not in the lexical space. -/
def xsdNNILex (s : String) : Option Nat :=
  match s.toList with
  | '+' :: ds => xsdDigits ds
  | '-' :: ds => (xsdDigits ds).bind fun n => if n = 0 then some 0 else none
  | ds => xsdDigits ds

/-- The examples of §3.4.20.1, "1, 0, 12678967543233, +100000", and the
sign rules. -/
theorem xsdNNILex_examples :
    xsdNNILex "1" = some 1 ∧ xsdNNILex "0" = some 0 ∧
    xsdNNILex "12678967543233" = some 12678967543233 ∧ xsdNNILex "+100000" = some 100000 ∧
    xsdNNILex "-0" = some 0 ∧ xsdNNILex "-1" = none ∧ xsdNNILex "" = none ∧
    xsdNNILex "+" = none ∧ xsdNNILex "1.0" = none := by decide

/-- Direct Semantics §2.1 for xsd:nonNegativeInteger: "If, however, D
contains a datatype DT from the OWL 2 datatype map, then NLS(DT), NFS(DT),
(DT)DT, ( LV , DT )LS for each LV ∈ NLS(DT), and ( F , v )FS for each ( F , v
) ∈ NFS(DT) are required to coincide with the definitions for DT in the
OWL 2 datatype map." In the OWL 2 datatype map, (xsd:nonNegativeInteger)DT
is "the infinite set {0,1,2,...}" (XML Schema 1.1 Part 2 §3.4.20) and
NLS and ⋅LS are `xsdNNILex`.

`Val` is an abstract type, so the values can only be required to coincide
up to a renaming: an injective `ι` from {0,1,2,...} into `Val` that carries
the XSD lexical mapping to ⋅LS and onto (DT)DT. NFS and ⋅FS are left out:
facets are not formalised, and nothing here depends on them. -/
def CoincidesNNI (D : DatatypeMap) : Prop :=
  D.ndt V.xsdNonNegativeInteger = true →
    ∃ ι : Nat → D.Val, (∀ m n, ι m = ι n → m = n) ∧
      (∀ LV, D.ls V.xsdNonNegativeInteger LV = (xsdNNILex LV).map ι) ∧
      (∀ v, D.vs V.xsdNonNegativeInteger v ↔ ∃ n, v = ι n)

/-- The §2.1 requirement implies `SeparatesCards`. A map without
xsd:nonNegativeInteger gives the two literals no value at all. -/
theorem separates_of_coincides {D : DatatypeMap} (h : CoincidesNNI D) : D.SeparatesCards := by
  intro v h0 h1
  cases hn : D.ndt V.xsdNonNegativeInteger
  · have := D.ls_ndt _ _ _ h0
    simp only [nnLit] at this
    rw [hn] at this; cases this
  · obtain ⟨ι, hι, hls, -⟩ := h hn
    have e0 : xsdNNILex (toString 0) = some 0 := by decide
    have e1 : xsdNNILex (toString 1) = some 1 := by decide
    have h0' : D.ls V.xsdNonNegativeInteger (toString 0) = some v := h0
    have h1' : D.ls V.xsdNonNegativeInteger (toString 1) = some v := h1
    rw [hls, e0] at h0'
    rw [hls, e1] at h1'
    simp only [Option.map_some, Option.some.injEq] at h0' h1'
    exact absurd (hι 0 1 (h0'.trans h1'.symm)) (by decide)

/-- A datatype map that contains xsd:nonNegativeInteger as the OWL 2
datatype map defines it, with the values {0,1,2,...} themselves. -/
def Dnni : DatatypeMap where
  Val := Nat
  ndt := fun i => i == V.xsdNonNegativeInteger
  vs := fun DT _ => DT = V.xsdNonNegativeInteger
  ls := fun DT LV => if DT = V.xsdNonNegativeInteger then xsdNNILex LV else none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by
    intro DT LV v h
    by_cases hd : DT = V.xsdNonNegativeInteger
    · simp [hd]
    · simp [hd] at h
  ls_vs := by
    intro DT LV v h
    by_cases hd : DT = V.xsdNonNegativeInteger
    · exact hd
    · simp [hd] at h
  nfs_ndt := by intro _ _ _ h; cases h
  fs_vs := by intro _ _ _ _ h; cases h
  val_vs := fun _ => ⟨V.xsdNonNegativeInteger, by decide, rfl⟩

theorem Dnni_contains : Dnni.ndt V.xsdNonNegativeInteger = true := by decide

theorem Dnni_coincides : CoincidesNNI Dnni := fun _ =>
  ⟨id, fun _ _ h => h, fun LV => by simp [Dnni], fun v => ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩⟩

/-- `PR1SoundHyp` is not vacuous for a datatype map that contains
xsd:nonNegativeInteger and meets §2.1 for it: the non-vacuity instance meets
it and both sides of the conclusion hold. -/
theorem pr1Sound_hyp_Dnni (rd : Reading) :
    PR1SoundHyp Dnni NonVacuity.Onv NonVacuity.O2nv ∧
    DEntails Dnni NonVacuity.Onv NonVacuity.O2nv ∧
    FOEntails ((RLTheory Dnni).add (rd.FO (RDF NonVacuity.Onv))) (FOex (RDF NonVacuity.O2nv)) :=
  pr1Sound_hyp_onv Dnni (separates_of_coincides Dnni_coincides) rd

end Gap
end Sound
end Full
end OwlRlPr1
