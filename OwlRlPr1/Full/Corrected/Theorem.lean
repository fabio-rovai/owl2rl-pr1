import OwlRlPr1.Full.Sound.Main
import OwlRlPr1.Full.Sound.Gaps
import OwlRlPr1.Full.Complete.Theorem
import OwlRlPr1.Full.Complete.Guarded

/-!
# Theorem PR1, corrected: both directions

`PR1CorrectedHyp` is the union of the hypotheses the two directions need:

* `PR1RepairedHyp` (Full/Statement.lean): PR1's own hypotheses and repairs
  (a) to (d);
* `fresh1`, repair (e) (Finding 8, Complete/Statement.lean): the datatypes O1
  defines are new names;
* `reserved1` and `cards` (Gaps A and B, Sound/Gaps.lean): conditions of the
  Recommendation that `Ontology.InRL` and `DatatypeMap` left out, Structural
  Spec §5.1 to §5.6 (`reservedOK_iff_sec5`) and the coincidence requirement
  of Direct Semantics §2.1 for xsd:nonNegativeInteger
  (`separates_of_coincides`).

`pr1Corrected` proves the conclusion of Theorem PR1 for every datatype map
and both readings of blank nodes: completeness from
`Complete.pr1Repaired2_complete`, soundness from `Sound.pr1_sound`.
`pr1CorrectedData` does the same for the variant of repair (b) that keeps
qualified data maximum cardinalities and adds cls-maxdqc1 and cls-maxdqc2.
`pr1CorrectedGuarded` does it for the variant of repair (a) that keeps
anonymous individuals and guards prp-key (Complete/Guarded.lean).
`pr1Corrected_nonvacuous` shows the hypotheses hold, with both sides of the
conclusion true, for a concrete datatype map that meets the coincidence
requirement.
-/

namespace OwlRlPr1
namespace Full

/-- The hypotheses of the corrected Theorem PR1. -/
structure PR1CorrectedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedHyp D O1 O2 where
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

/-- Theorem PR1, corrected. -/
def PR1Corrected (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1CorrectedHyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

/-- The hypotheses of the corrected theorem with the data-rule variant of
repair (b). -/
structure PR1CorrectedDataHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedDataHyp D O1 O2 where
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

def PR1CorrectedData (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1CorrectedDataHyp D O1 O2 → PR1Conclusion D (RLTheoryData D) rd O1 O2

/-- **Theorem PR1, corrected**, for every datatype map and both readings. -/
theorem pr1Corrected (D : DatatypeMap) (rd : Reading) : PR1Corrected D rd :=
  fun O1 O2 h =>
    ⟨Complete.pr1Repaired2_complete D rd O1 O2 ⟨h.toPR1RepairedHyp, h.fresh1⟩,
     Sound.pr1_sound D rd O1 O2 ⟨h.toPR1RepairedHyp, h.reserved1, h.cards⟩⟩

/-- The corrected theorem with the data-rule variant of repair (b). -/
theorem pr1CorrectedData (D : DatatypeMap) (rd : Reading) : PR1CorrectedData D rd :=
  fun O1 O2 h =>
    ⟨Complete.pr1RepairedData2_complete D rd O1 O2 ⟨h.toPR1RepairedDataHyp, h.fresh1⟩,
     Sound.pr1Data_sound D rd O1 O2 ⟨h.toPR1RepairedDataHyp, h.reserved1, h.cards⟩⟩

/-- The hypotheses of the corrected theorem with the guarded variant of
repair (a): anonymous individuals stay in O1, prp-key is guarded on its
subjects and key values, and O1 declares its named individuals. -/
structure PR1CorrectedGuardedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedGuardedHyp D O1 O2 where
  fresh1 : O1.FreshDatatypes D
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

def PR1CorrectedGuarded (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1CorrectedGuardedHyp D O1 O2 →
    PR1Conclusion D (RLTheoryGuarded D) rd O1 O2

/-- The corrected theorem with the guarded variant of repair (a). -/
theorem pr1CorrectedGuarded (D : DatatypeMap) (rd : Reading) : PR1CorrectedGuarded D rd :=
  fun O1 O2 h =>
    ⟨Complete.pr1RepairedGuarded_complete D rd O1 O2 h.toPR1RepairedGuardedHyp h.fresh1,
     Sound.pr1Guarded_sound D rd O1 O2 ⟨h.toPR1RepairedGuardedHyp, h.reserved1, h.cards⟩⟩

/-- The hypotheses are not vacuous: they hold for `Onv` and `O2nv` with the
datatype map `Dnni`, which contains xsd:nonNegativeInteger and meets the
coincidence requirement of Direct Semantics §2.1, and both sides of the
conclusion hold. -/
theorem pr1Corrected_nonvacuous (rd : Reading) :
    PR1CorrectedHyp Sound.Gap.Dnni NonVacuity.Onv NonVacuity.O2nv ∧
    DEntails Sound.Gap.Dnni NonVacuity.Onv NonVacuity.O2nv ∧
    FOEntails ((RLTheory Sound.Gap.Dnni).add (rd.FO (RDF NonVacuity.Onv)))
      (FOex (RDF NonVacuity.O2nv)) := by
  obtain ⟨h, hd, hf⟩ := Sound.Gap.pr1Sound_hyp_Dnni rd
  exact ⟨⟨h.toPR1RepairedHyp, by decide, h.reserved1, h.cards⟩, hd, hf⟩

end Full
end OwlRlPr1
