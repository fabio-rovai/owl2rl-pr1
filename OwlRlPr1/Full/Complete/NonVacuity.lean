import OwlRlPr1.Full.Complete.Theorem
import OwlRlPr1.Full.NonVacuity

/-!
# `PR1Repaired2Hyp` is satisfiable with a non-trivial entailment

The pair of `Full/NonVacuity.lean`, whose O1 has a subclass axiom with an
existential, a universal, an intersection, assertions and declarations,
meets `PR1Repaired2Hyp` for every datatype map, and `pr1Repaired2_complete`
yields the first-order entailment from the Direct Semantics one, which
`NonVacuity.onv_fo` derived by hand with cls-svf1 and cax-sco.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open NonVacuity

theorem onv_fresh (D : DatatypeMap) : Onv.FreshDatatypes D := by
  intro DT hDT
  have : Onv.definedDatatypes = [] := by decide
  rw [this] at hDT
  nomatch hDT

theorem onv_repaired2_hyp (D : DatatypeMap) : PR1Repaired2Hyp D Onv O2nv :=
  ⟨onv_repaired_hyp D, onv_fresh D⟩

theorem onv_complete (D : DatatypeMap) (rd : Reading) :
    FOEntails ((RLTheory D).add (rd.FO (RDF Onv))) (FOex (RDF O2nv)) :=
  pr1Repaired2_complete D rd Onv O2nv (onv_repaired2_hyp D) (onv_dentails D)

end Complete
end Full
end OwlRlPr1
