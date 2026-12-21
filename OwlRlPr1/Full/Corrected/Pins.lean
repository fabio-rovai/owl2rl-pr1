import OwlRlPr1.Full.Corrected.Theorem
import OwlRlPr1.Full.Corrected.Witnesses
import OwlRlPr1.Full.Corrected.Xsd

/-!
# Axiom pins for the corrected Theorem PR1

One `#guard_msgs` pin per theorem stated in `OwlRlPr1/Full/Corrected/`, with
its exact `#print axioms` footprint. A `sorry`, a `native_decide` or a new
`axiom` changes a footprint and fails the build.
-/

/-- info: 'OwlRlPr1.Full.pr1Corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.pr1Corrected

/-- info: 'OwlRlPr1.Full.pr1CorrectedData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.pr1CorrectedData

/-- info: 'OwlRlPr1.Full.pr1Corrected_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.pr1Corrected_nonvacuous

/-- info: 'OwlRlPr1.Full.pr1CorrectedGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.pr1CorrectedGuarded

/-- info: 'OwlRlPr1.Full.Witnesses.witnesses_reservedOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Witnesses.witnesses_reservedOK

/-- info: 'OwlRlPr1.Full.Witnesses.finding8_maps_coincide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Witnesses.finding8_maps_coincide

/-- info: 'OwlRlPr1.Full.Witnesses.finding8_survives_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Witnesses.finding8_survives_gaps

/-- info: 'OwlRlPr1.Full.Witnesses.finding8_nonempty_survives_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Witnesses.finding8_nonempty_survives_gaps

/-- info: 'OwlRlPr1.Full.Witnesses.pr1_original_false_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Witnesses.pr1_original_false_closed

/-- info: 'OwlRlPr1.Full.Xsd.xsdIntLex_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.xsdIntLex_examples

/-- info: 'OwlRlPr1.Full.Xsd.xsdStringLex_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.xsdStringLex_examples

/-- info: 'OwlRlPr1.Full.Xsd.Dxsd_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.Dxsd_contains

/-- info: 'OwlRlPr1.Full.Xsd.Dxsd_coincides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.Dxsd_coincides

/-- info: 'OwlRlPr1.Full.Xsd.Dxsd_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.Dxsd_separates

/-- info: 'OwlRlPr1.Full.Xsd.Dxsd_side_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.Dxsd_side_conditions

/-- info: 'OwlRlPr1.Full.Xsd.prof1_Dxsd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.prof1_Dxsd

/-- info: 'OwlRlPr1.Full.Xsd.pr1_fails_Dxsd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.pr1_fails_Dxsd

/-- info: 'OwlRlPr1.Full.Xsd.pr1_original_false_Dxsd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OwlRlPr1.Full.Xsd.pr1_original_false_Dxsd
