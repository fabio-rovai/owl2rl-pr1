import OwlRlPr1.Full.Corrected.Theorem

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
