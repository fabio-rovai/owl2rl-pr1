import OwlRlPr1.Full.Sound.ReadBack

/-!
# The soundness direction of the repaired Theorem PR1

`PR1Sound` is `PR1Repaired` with two more hypotheses. Each closes a gap of
the first formalisation that the soundness proof found, and each has a
counterexample to the soundness direction of `PR1Repaired` without it
(Gaps A and B, `Sound/Gaps.lean`). Neither asks for more than the
Recommendation does:

* `reserved1`: O1 uses reserved IRIs only as the built-in entities of
  Structural Spec Table 5 (`Ontology.ReservedOK`). This is exactly
  Structural Spec §5.1-§5.6 (`Sound.Gap.reservedOK_iff_sec5`), which OWL 2
  DL requires and `Ontology.InRL` does not check.
* `cards`: the datatype map gives the cardinality literals
  "0"^^xsd:nonNegativeInteger and "1"^^xsd:nonNegativeInteger different
  values if it gives them values (`DatatypeMap.SeparatesCards`). The OWL 2
  datatype map does, and Direct Semantics §2.1 requires a datatype map that
  contains xsd:nonNegativeInteger to agree with it; that requirement implies
  the condition (`Sound.Gap.separates_of_coincides`), and `DatatypeMap` does
  not impose it.

The soundness direction holds for both readings of the premise
(`pr1_sound`), and likewise for the two alternative repairs
(`pr1Data_sound`, `pr1Guarded_sound`).

The proof: from a model J of O1, `Sound/Model.lean` builds a first-order
structure; all 78 rules hold in it (`Sound/Rules.lean`), RDF(O1) holds in it
(`Sound/Axioms.lean`), so FO(RDF(O2)) holds in it by the entailment, and J
then satisfies O2 (`Sound/ReadBack.lean`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full

/-- The repaired hypotheses with the two further repairs. -/
structure PR1SoundHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop extends PR1RepairedHyp D O1 O2 where
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

/-- Theorem PR1 with repairs (a) to (d) and the two conditions of Gaps A and B. -/
def PR1Sound (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1SoundHyp D O1 O2 → PR1Conclusion D (RLTheory D) rd O1 O2

/-- `PR1RepairedDataHyp` with the two further repairs. -/
structure PR1SoundDataHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedDataHyp D O1 O2 where
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

def PR1SoundData (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1SoundDataHyp D O1 O2 → PR1Conclusion D (RLTheoryData D) rd O1 O2

/-- `PR1RepairedGuardedHyp` with the two further repairs. -/
structure PR1SoundGuardedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop
    extends PR1RepairedGuardedHyp D O1 O2 where
  reserved1 : O1.ReservedOK
  cards : D.SeparatesCards

def PR1SoundGuarded (D : DatatypeMap) (rd : Reading) : Prop :=
  ∀ O1 O2 : Ontology, PR1SoundGuardedHyp D O1 O2 → PR1Conclusion D (RLTheoryGuarded D) rd O1 O2

namespace Sound

/-- The common argument: a rule set that holds in the structure built from
every model of O1 is sound for O1 and O2. -/
theorem sound_of {D : DatatypeMap} {Rs : Theory} (rd : Reading) {O1 O2 : Ontology}
    (rl1 : O1.InRL) (map1 : O1.OverMap D) (pun1 : O1.NoPunning) (res1 : O1.ReservedOK)
    (noAnn1 : O1.NoAnnotationPropertyAxioms) (rl2 : O2.InRL) (rep2 : O2.RepairedO2)
    (map2 : O2.OverMap D) (keep : ∀ J : Interp D, J.Obj → Prop)
    (keep_named : ∀ (J : Interp D) a, keep J (J.ind (.named a)))
    (keep_anon : ∀ (J : Interp D), ∀ x ∈ O1.anons, keep J (J.ind (.anon x)))
    (hR : ∀ (J : Interp D) (β' : BNode → E ⟨D, O1, J, keep J, keep_named J⟩)
      (ρ : Var → E ⟨D, O1, J, keep J, keep_named J⟩),
      ∀ φ, Rs φ → φ.sat (model ⟨D, O1, J, keep J, keep_named J⟩ β') ρ) :
    FOEntails (Rs.add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2 := by
  intro hfo I ⟨f, hf⟩
  let c : Ctx := ⟨D, O1, I.reinterp f, keep (I.reinterp f), keep_named (I.reinterp f)⟩
  have hG : GHyp c :=
    { o := ⟨pun1, res1, rl1.2.1.2.1, map1.1⟩, sat := hf, rl := rl1, noAnn := noAnn1,
      anon := keep_anon (I.reinterp f) }
  let ρ : Var → E c := fun _ => .junk
  have h2 := hfo (model c (β c)) ρ (fun ψ hψ => by
    rcases hψ with rfl | hψ
    · exact FO_holds hG rd ρ
    · exact hR _ (β c) ρ ψ hψ)
  obtain ⟨β₂, hβ₂⟩ := sat_FOex.1 h2
  exact ⟨f, readback (c := c) ⟨rl2, rep2, map2⟩ (holds2_of hβ₂)⟩

/-- The soundness direction of `PR1Sound`, for both readings of the
premise. -/
theorem pr1_sound (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1SoundHyp D O1 O2) :
    FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2 :=
  sound_of rd h.rl1 h.map1 h.pun1 h.reserved1 h.noAnn1 h.rl2 h.o2 h.map2 (fun J => J.named)
    (fun J => J.named_ok) (fun J x hx => by rw [h.anon1] at hx; cases hx)
    (fun _ _ ρ => models_RLTheory h.cards (fun _ h => h) ρ)

/-- The soundness direction of `PR1SoundData`: qualified data
maximum cardinality allowed in O1, with cls-maxdqc1 and cls-maxdqc2 added. -/
theorem pr1Data_sound (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1SoundDataHyp D O1 O2) :
    FOEntails ((RLTheoryData D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2 :=
  sound_of rd h.rl1 h.map1 h.pun1 h.reserved1 h.noAnn1 h.rl2 h.o2 h.map2 (fun J => J.named)
    (fun J => J.named_ok) (fun J x hx => by rw [h.anon1] at hx; cases hx)
    (fun _ _ ρ => models_RLTheoryData h.cards (fun _ h => h) ρ)

/-- The soundness direction of `PR1SoundGuarded`: anonymous individuals
allowed in O1, prp-key guarded. The structure keeps every object, so it needs
no condition on anonymous individuals. -/
theorem pr1Guarded_sound (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1SoundGuardedHyp D O1 O2) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1))) (FOex (RDF O2)) → DEntails D O1 O2 :=
  sound_of rd h.rl1 h.map1 h.pun1 h.reserved1 h.noAnn1 h.rl2 h.o2 h.map2 (fun _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ ρ => models_RLTheoryGuarded h.cards ρ)

/-- So `PR1Sound` reduces to its "if" direction. -/
theorem pr1Sound_iff_complete (D : DatatypeMap) (rd : Reading) :
    PR1Sound D rd ↔ ∀ O1 O2, PR1SoundHyp D O1 O2 →
      DEntails D O1 O2 → FOEntails ((RLTheory D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  ⟨fun h O1 O2 hh => (h O1 O2 hh).1,
   fun h O1 O2 hh => ⟨h O1 O2 hh, pr1_sound D rd O1 O2 hh⟩⟩

end Sound
end Full
end OwlRlPr1
