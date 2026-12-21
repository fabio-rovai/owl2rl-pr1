import OwlRlPr1.Full.Corrected.Theorem
import OwlRlPr1.Full.Findings
import OwlRlPr1.Full.Port

/-!
# A datatype map with xsd:integer, xsd:nonNegativeInteger and xsd:string

Findings 1 to 4 and the port of PROF-2 hold for every datatype map that meets
a side condition: distinct data values for `"5"^^xsd:integer` and
`"6"^^xsd:integer` (`Findings.prof1_letter`) and a data value for
`"1"^^xsd:string` (`Port.pr1_fails_letter`, `Port.pr1_original_false`).
`Dxsd` is a concrete map that meets both and also meets the coincidence
requirement of Direct Semantics §2.1 for xsd:nonNegativeInteger
(`Sound.Gap.CoincidesNNI`), so the side conditions are not vacuous for maps
that respect the OWL 2 datatype map.

The lexical spaces and lexical mappings are those of XML Schema 1.1 Part 2
(https://www.w3.org/TR/xmlschema11-2/): §3.4.13.1 for xsd:integer,
§3.4.20.1 for xsd:nonNegativeInteger (`Sound.Gap.xsdNNILex`) and §3.3.1.2
for xsd:string. Values of xsd:integer and xsd:nonNegativeInteger are Lean
integers, so (xsd:nonNegativeInteger)DT is a subset of (xsd:integer)DT, as
in XML Schema. NFS and ⋅FS are empty: facets are not formalised, as in
`CoincidesNNI`.
-/

namespace OwlRlPr1
namespace Full
namespace Xsd

open Sound.Gap

/-- The Char production of XML 1.0 (Fifth Edition), §2.2
(https://www.w3.org/TR/xml/): "Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] |
[#xE000-#xFFFD] | [#x10000-#x10FFFF]". XML Schema 1.1 Part 2 §3.3.1.1: "It
is ·implementation-defined· whether an implementation of this specification
supports the Char production from [XML], or that from [XML 1.0], or both."
-/
def xmlChar (c : Char) : Bool :=
  c.val == 0x9 || c.val == 0xA || c.val == 0xD ||
  (0x20 ≤ c.val && c.val ≤ 0xD7FF) || (0xE000 ≤ c.val && c.val ≤ 0xFFFD) ||
  (0x10000 ≤ c.val && c.val ≤ 0x10FFFF)

/-- The value space of xsd:string, XML Schema 1.1 Part 2 §3.3.1.1: "the set
of finite-length sequences of zero or more characters (as defined in [XML])
that ·match· the Char production from [XML]". -/
abbrev XString := { s : String // s.toList.all xmlChar = true }

/-- The lexical space and lexical mapping of xsd:string, §3.3.1.2: the
lexical space is the same set of sequences, and "The ·lexical mapping· for
string is ·stringLexicalMap·, ... a subset of the identity function." -/
def xsdStringLex (s : String) : Option XString :=
  if h : s.toList.all xmlChar = true then some ⟨s, h⟩ else none

/-- The lexical space and lexical mapping of xsd:integer, §3.4.13.1:
"integer has a lexical representation consisting of a finite-length sequence
of one or more decimal digits (#x30-#x39) with an optional leading sign. If
the sign is omitted, "+" is assumed." The value space is "the infinite set
{...,-2,-1,0,1,2,...}" (§3.4.13). -/
def xsdIntLex (s : String) : Option Int :=
  match s.toList with
  | '+' :: ds => (xsdDigits ds).map Int.ofNat
  | '-' :: ds => (xsdDigits ds).map fun n => -(Int.ofNat n)
  | ds => (xsdDigits ds).map Int.ofNat

/-- The examples of §3.4.13.1, "-1, 0, 12678967543233, +100000", and some
strings outside the lexical space. -/
theorem xsdIntLex_examples :
    xsdIntLex "-1" = some (-1) ∧ xsdIntLex "0" = some 0 ∧
    xsdIntLex "12678967543233" = some 12678967543233 ∧ xsdIntLex "+100000" = some 100000 ∧
    xsdIntLex "-0" = some 0 ∧ xsdIntLex "" = none ∧ xsdIntLex "+" = none ∧
    xsdIntLex "1.0" = none ∧ xsdIntLex "--1" = none := by decide

/-- A string of XML characters is in the lexical space of xsd:string and
maps to itself; a string with #x0 or #xFFFE is not. -/
theorem xsdStringLex_examples :
    (xsdStringLex "1").map Subtype.val = some "1" ∧
    (xsdStringLex "").map Subtype.val = some "" ∧
    xsdStringLex "a\x00b" = none ∧ xsdStringLex "￾" = none := by decide

/-- The datatype map with NDT = { xsd:integer, xsd:nonNegativeInteger,
xsd:string }. -/
def Dxsd : DatatypeMap where
  Val := Int ⊕ XString
  ndt := fun i => i == V.xsdInteger || i == V.xsdNonNegativeInteger || i == V.xsdString
  vs := fun DT v =>
    (DT = V.xsdInteger ∧ v.isLeft = true) ∨
    (DT = V.xsdNonNegativeInteger ∧ ∃ n : Nat, v = .inl (Int.ofNat n)) ∨
    (DT = V.xsdString ∧ v.isRight = true)
  ls := fun DT LV =>
    if DT = V.xsdInteger then (xsdIntLex LV).map .inl
    else if DT = V.xsdNonNegativeInteger then (xsdNNILex LV).map fun n => .inl (Int.ofNat n)
    else if DT = V.xsdString then (xsdStringLex LV).map .inr
    else none
  nfs := fun _ _ _ => false
  fs := fun _ _ _ _ => False
  ndt_literal := by decide
  ls_ndt := by
    intro DT LV v h
    by_cases h1 : DT = V.xsdInteger
    · subst h1; decide
    by_cases h2 : DT = V.xsdNonNegativeInteger
    · subst h2; decide
    by_cases h3 : DT = V.xsdString
    · subst h3; decide
    simp [h1, h2, h3] at h
  ls_vs := by
    intro DT LV v h
    by_cases h1 : DT = V.xsdInteger
    · subst h1
      simp only at h
      cases hx : xsdIntLex LV <;> rw [hx] at h <;> simp at h
      subst h
      exact Or.inl ⟨rfl, rfl⟩
    by_cases h2 : DT = V.xsdNonNegativeInteger
    · subst h2
      simp only [if_neg h1] at h
      cases hx : xsdNNILex LV <;> rw [hx] at h <;> simp at h
      subst h
      exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
    by_cases h3 : DT = V.xsdString
    · subst h3
      simp only [if_neg h1, if_neg h2] at h
      cases hx : xsdStringLex LV <;> rw [hx] at h <;> simp at h
      subst h
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    simp [h1, h2, h3] at h
  nfs_ndt := by intro _ _ _ h; cases h
  fs_vs := by intro _ _ _ _ h; cases h
  val_vs := by
    intro v
    cases v with
    | inl _ => exact ⟨V.xsdInteger, by decide, Or.inl ⟨rfl, rfl⟩⟩
    | inr _ => exact ⟨V.xsdString, by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

instance : DecidableEq Dxsd.Val := inferInstanceAs (DecidableEq (Int ⊕ XString))

/-- NDT contains the three datatypes. -/
theorem Dxsd_contains :
    Dxsd.ndt V.xsdInteger = true ∧ Dxsd.ndt V.xsdNonNegativeInteger = true ∧
    Dxsd.ndt V.xsdString = true := by decide

/-- `Dxsd` meets the coincidence requirement of Direct Semantics §2.1 for
xsd:nonNegativeInteger, with ι n = n. -/
theorem Dxsd_coincides : CoincidesNNI Dxsd := by
  intro _
  have h1 : V.xsdNonNegativeInteger ≠ V.xsdInteger := by decide
  refine ⟨fun n => .inl (Int.ofNat n), ?_, ?_, ?_⟩
  · intro m n h
    exact Int.ofNat.inj (Sum.inl.inj h)
  · intro LV
    dsimp only [Dxsd]
    rw [if_neg h1, if_pos rfl]
  · intro v
    show (V.xsdNonNegativeInteger = V.xsdInteger ∧ _) ∨
      (V.xsdNonNegativeInteger = V.xsdNonNegativeInteger ∧ _) ∨
      (V.xsdNonNegativeInteger = V.xsdString ∧ _) ↔ _
    have h3 : V.xsdNonNegativeInteger ≠ V.xsdString := by decide
    simp only [h1, h3, false_and, true_and, false_or, or_false]
    exact Iff.rfl

/-- Gap B's condition holds for `Dxsd`. -/
theorem Dxsd_separates : Dxsd.SeparatesCards := separates_of_coincides Dxsd_coincides

/-- The side conditions of Finding 4 and of the port of PROF-2: `"5"` and
`"6"` have distinct values in (xsd:integer)DT, and `"1"^^xsd:string` has a
value. -/
theorem Dxsd_side_conditions :
    Dxsd.value Findings.five = some (.inl 5) ∧ Dxsd.value Findings.six = some (.inl 6) ∧
    (Dxsd.value Port.one).isSome = true := by decide

/-- Finding 4 (PROF-1 to the letter) for `Dxsd`. -/
theorem prof1_Dxsd (rd : Reading) :
    PR1Hyp Dxsd Findings.O1d Findings.O2d ∧ DEntails Dxsd Findings.O1d Findings.O2d ∧
    ¬ FOEntails ((RLTheory Dxsd).add (rd.FO (RDF Findings.O1d)))
      (FOex (RDF Findings.O2d)) :=
  Findings.prof1_letter Dxsd Dxsd_side_conditions.1 Dxsd_side_conditions.2.1
    (fun h => absurd (Sum.inl.inj h) (by decide)) rd

/-- The port of PROF-2 to the letter for `Dxsd` and the OWL 2 RL/RDF rules. -/
theorem pr1_fails_Dxsd :
    PR1Hyp Dxsd Port.O1f Port.O2f ∧
    FOEntails ((RLTheory Dxsd).add (FOex (RDF Port.O1f))) (FOex (RDF Port.O2f)) ∧
    FOEntails ((RLTheory Dxsd).add (FOsk (RDF Port.O1f))) (FOex (RDF Port.O2f)) ∧
    ¬ DEntails Dxsd Port.O1f Port.O2f :=
  Port.pr1_fails_letter Dxsd Dxsd_side_conditions.2.2 (RLTheory Dxsd)
    (Port.prpKey1_mem Dxsd) (Port.eqRepS_mem Dxsd) (Port.prpFp_mem Dxsd)

/-- PR1 as stated is false for `Dxsd`, under both readings. -/
theorem pr1_original_false_Dxsd (rd : Reading) : ¬ PR1Original Dxsd rd :=
  Port.pr1_original_false Dxsd Dxsd_side_conditions.2.2 rd

end Xsd
end Full
end OwlRlPr1
