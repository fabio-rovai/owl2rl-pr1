import OwlRlPr1.Full.Corrected.Theorem
import OwlRlPr1.Full.Findings
import OwlRlPr1.Full.Port
import OwlRlPr1.Full.Complete.Finding
import OwlRlPr1.Full.Complete.Guarded

/-!
# The counterexamples survive Gaps A and B

Gaps A and B (Sound/Gaps.lean) are conditions of the Recommendation that our
first formalisation left out: reserved IRIs only as the built-in entities
(Structural Spec §5.1 to §5.6, `Ontology.ReservedOK`) and the coincidence
requirement of Direct Semantics §2.1 for xsd:nonNegativeInteger
(`Sound.Gap.CoincidesNNI`). A counterexample built while those conditions
were missing could be an artefact of the gaps rather than a defect of
Theorem PR1. This module checks that none is:

* `witnesses_reservedOK`: every ontology used as a witness by Findings 1 to
  4, by the letter-compliant port of PROF-2 and by Finding 8, and the
  guarded non-vacuity instance, meets Structural Spec §5.
* `finding8_maps_coincide`: the datatype maps of Finding 8 do not contain
  xsd:nonNegativeInteger, so they meet the coincidence requirement.
* Findings 1 to 3 hold for every datatype map, in particular for `Dnni`,
  which meets the requirement (`Sound.Gap.Dnni_coincides`).
* `finding8_survives_gaps`, `finding8_nonempty_survives_gaps`: the Finding 8
  witnesses meet `PR1SoundHyp`, so repair (e) is needed even with both gaps
  closed.
-/

namespace OwlRlPr1
namespace Full
namespace Witnesses

/-- Every witness ontology meets Structural Spec §5.1 to §5.6. -/
theorem witnesses_reservedOK :
    Findings.O1g.ReservedOK ∧ Findings.O2g.ReservedOK ∧
    Findings.O1h.ReservedOK ∧ Findings.O2iri.ReservedOK ∧ Findings.O2ann.ReservedOK ∧
    Findings.O2a.ReservedOK ∧ Findings.O1d.ReservedOK ∧ Findings.O2d.ReservedOK ∧
    Port.O1f.ReservedOK ∧ Port.O2f.ReservedOK ∧
    Complete.O1e.ReservedOK ∧ Complete.O2e.ReservedOK ∧
    Complete.GuardedNV.O1k.ReservedOK ∧ Complete.GuardedNV.O2k.ReservedOK :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The datatype maps of Finding 8 meet the coincidence requirement for
xsd:nonNegativeInteger: none of them contains it. -/
theorem finding8_maps_coincide :
    Sound.Gap.CoincidesNNI Complete.D8 ∧ Sound.Gap.CoincidesNNI Complete.D9 ∧
    Sound.Gap.CoincidesNNI Complete.Dbar :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
   fun h => absurd h (by decide)⟩

/-- Finding 8 with both gaps closed: the witness meets `PR1SoundHyp`, the
Direct Semantics entailment holds and the first-order one fails. -/
theorem finding8_survives_gaps (rd : Reading) :
    PR1SoundHyp Complete.D8 Complete.O1e Complete.O2e ∧
    DEntails Complete.D8 Complete.O1e Complete.O2e ∧
    ¬ FOEntails ((RLTheory Complete.D8).add (rd.FO (RDF Complete.O1e)))
      (FOex (RDF Complete.O2e)) := by
  obtain ⟨h, hd, hf⟩ := Complete.finding8 rd
  exact ⟨⟨h, witnesses_reservedOK.2.2.2.2.2.2.2.2.2.2.1,
    Sound.Gap.separates_of_coincides finding8_maps_coincide.1⟩, hd, hf⟩

/-- The same with every value space nonempty. -/
theorem finding8_nonempty_survives_gaps (rd : Reading) :
    PR1SoundHyp Complete.D9 Complete.O1e Complete.O2e ∧
    DEntails Complete.D9 Complete.O1e Complete.O2e ∧
    ¬ FOEntails ((RLTheory Complete.D9).add (rd.FO (RDF Complete.O1e)))
      (FOex (RDF Complete.O2e)) := by
  obtain ⟨h, hd, hf⟩ := Complete.finding8_nonempty rd
  exact ⟨⟨h, witnesses_reservedOK.2.2.2.2.2.2.2.2.2.2.1,
    Sound.Gap.separates_of_coincides finding8_maps_coincide.2.1⟩, hd, hf⟩

/-- Theorem PR1 as stated is false for a datatype map that meets the
coincidence requirement, on a witness that meets Structural Spec §5. -/
theorem pr1_original_false_closed (rd : Reading) :
    Findings.O1g.ReservedOK ∧ Findings.O2g.ReservedOK ∧
    Sound.Gap.CoincidesNNI Sound.Gap.Dnni ∧ ¬ PR1Original Sound.Gap.Dnni rd :=
  ⟨witnesses_reservedOK.1, witnesses_reservedOK.2.1, Sound.Gap.Dnni_coincides,
   Findings.pr1_original_false_any _ rd⟩

end Witnesses
end Full
end OwlRlPr1
