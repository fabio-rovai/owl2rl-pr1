import OwlRlPr1.Full.Complete.Statement

/-!
# A finite literal table, and the datatype maps that agree with it

XSD value spaces are not formalised here (`Full/Datatype.lean`), so the no
side cannot speak about the OWL 2 datatype map itself. It speaks instead
about every datatype map that agrees with a finite table on the literals and
datatypes the table lists. The table gives, for each literal, a value class
(two literals with the same class have the same data value, with different
classes different values) or no value at all (the literal is not in VLT);
for each datatype, whether it is in NDT; and for each literal with a value
and each datatype in NDT, whether the value is in the value space
(`LitTable.Agrees`).

The table is produced by untrusted code (the front end classifies literals
by the XSD lexical rules of the datatypes it knows). Nothing here checks
that the OWL 2 datatype map agrees with it; trusting a verdict for that map
means trusting, or formalising, that classification for the literals the
table lists.

Two conditions of the corrected statement live on the `sound` branch and are
copied here verbatim until it merges: `ReservedIRIs` is `Ontology.ReservedOK`
of `Full/Sound/Model.lean` and `SeparatesCards` is
`DatatypeMap.SeparatesCards` with `cardLit` for `nnLit`. Both are restated
under names that cannot clash with the originals.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full

/-- `"n"^^xsd:nonNegativeInteger`, the cardinality literal of Table 1 (the
`nnLit` of the `sound` branch). -/
def cardLit (n : Nat) : Literal := ⟨toString n, V.xsdNonNegativeInteger⟩

/-- The datatype map gives the cardinality literals 0 and 1 different values
when it gives them values (`DatatypeMap.SeparatesCards` on `sound`). -/
def SeparatesCards (D : DatatypeMap) : Prop :=
  ∀ v, D.value (cardLit 0) = some v → D.value (cardLit 1) ≠ some v

/-- Reserved IRIs identify only the built-in entities, Structural Spec
§5.1-§5.6 (`Ontology.ReservedOK` on `sound`). -/
def ReservedIRIs (O : Ontology) : Prop :=
  ∀ u ∈ O.uses, u.1.isReserved = true → u ∈ builtinDecls

instance (O : Ontology) : Decidable (ReservedIRIs O) := by
  unfold ReservedIRIs; exact inferInstance

/-- The hypotheses of the corrected statement as they will be on main:
`PR1Repaired2Hyp`, reserved IRIs only as built-ins in O1, and a datatype map
that separates the cardinality literals 0 and 1. -/
def CorrectedHyp (D : DatatypeMap) (O1 O2 : Ontology) : Prop :=
  PR1Repaired2Hyp D O1 O2 ∧ ReservedIRIs O1 ∧ SeparatesCards D

/-- Association-list lookup. -/
def lookupL {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: l, x => if a = x then some b else lookupL l x

theorem mem_of_lookupL {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {x : α} {b : β}, lookupL l x = some b → (x, b) ∈ l
  | [], _, _, h => nomatch h
  | (a, b') :: l, x, b, h => by
    simp only [lookupL] at h
    split at h
    · rename_i hax; subst hax; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookupL h)

/-- A finite literal table. `lits`: each literal with its value class, or
`none` when it has no data value. `ndt`: membership of datatypes in NDT.
`vs`: the pairs `(lt, dt)`, `dt` in NDT, whose value of `lt` is in the value
space of `dt`. -/
structure LitTable where
  lits : List (Literal × Option Nat)
  ndt : List (IRI × Bool)
  vs : List (Literal × IRI)
  deriving Repr

namespace LitTable
variable (tab : LitTable)

def cls? (lt : Literal) : Option (Option Nat) := lookupL tab.lits lt
def ndt? (dt : IRI) : Option Bool := lookupL tab.ndt dt
def inVS (lt : Literal) (dt : IRI) : Bool := tab.vs.contains (lt, dt)

/-- A datatype map agrees with the table on everything the table lists. -/
def Agrees (D : DatatypeMap) : Prop :=
  (∀ e ∈ tab.lits, (D.value e.1).isSome = e.2.isSome) ∧
  (∀ e₁ ∈ tab.lits, ∀ e₂ ∈ tab.lits, ∀ k₁ k₂, e₁.2 = some k₁ → e₂.2 = some k₂ →
    (D.value e₁.1 = D.value e₂.1 ↔ k₁ = k₂)) ∧
  (∀ e ∈ tab.ndt, D.ndt e.1 = e.2) ∧
  (∀ e ∈ tab.lits, ∀ d ∈ tab.ndt, d.2 = true → ∀ v, D.value e.1 = some v →
    (D.vs d.1 v ↔ (e.1, d.1) ∈ tab.vs))

variable {tab}
variable {D : DatatypeMap}

theorem value_some (h : tab.Agrees D) {lt : Literal} {k : Nat} (hc : tab.cls? lt = some (some k)) :
    ∃ v, D.value lt = some v := by
  have := h.1 _ (mem_of_lookupL hc)
  simp only [Option.isSome_some] at this
  exact Option.isSome_iff_exists.1 this

theorem value_none (h : tab.Agrees D) {lt : Literal} (hc : tab.cls? lt = some none) :
    D.value lt = none := by
  have := h.1 _ (mem_of_lookupL hc)
  simpa using this

theorem cls_of_value (h : tab.Agrees D) {lt : Literal} {c : Option Nat} {v : D.Val}
    (hc : tab.cls? lt = some c) (hv : D.value lt = some v) : ∃ k, c = some k := by
  have := h.1 _ (mem_of_lookupL hc)
  simp only [hv, Option.isSome_some] at this
  exact Option.isSome_iff_exists.1 this.symm

theorem value_eq_iff (h : tab.Agrees D) {lt₁ lt₂ : Literal} {k₁ k₂ : Nat}
    (h₁ : tab.cls? lt₁ = some (some k₁)) (h₂ : tab.cls? lt₂ = some (some k₂)) :
    D.value lt₁ = D.value lt₂ ↔ k₁ = k₂ :=
  h.2.1 _ (mem_of_lookupL h₁) _ (mem_of_lookupL h₂) k₁ k₂ rfl rfl

theorem ndt_eq (h : tab.Agrees D) {dt : IRI} {b : Bool} (hd : tab.ndt? dt = some b) :
    D.ndt dt = b :=
  h.2.2.1 _ (mem_of_lookupL hd)

theorem vs_iff (h : tab.Agrees D) {lt : Literal} {c : Option Nat} {dt : IRI}
    (hc : tab.cls? lt = some c) (hd : tab.ndt? dt = some true) {v : D.Val}
    (hv : D.value lt = some v) : D.vs dt v ↔ tab.inVS lt dt = true := by
  rw [h.2.2.2 _ (mem_of_lookupL hc) _ (mem_of_lookupL hd) rfl v hv]
  simp [inVS]

/-! ## SeparatesCards from the table -/

/-- The table lists the cardinality literals 0 and 1 and does not give them
the same value. -/
def separates (tab : LitTable) : Bool :=
  match tab.cls? (cardLit 0), tab.cls? (cardLit 1) with
  | some (some k₀), some (some k₁) => k₀ != k₁
  | some _, some _ => true
  | _, _ => false

theorem separatesCards (h : tab.Agrees D) (hs : tab.separates = true) : SeparatesCards D := by
  intro v h0 h1
  unfold separates at hs
  split at hs
  · rename_i k₀ k₁ hk₀ hk₁
    have := (value_eq_iff h hk₀ hk₁).1 (by rw [h0, h1])
    subst this; simp at hs
  · rename_i c₀ c₁ hnot hc₀ hc₁
    obtain ⟨k₀, rfl⟩ := cls_of_value h hc₀ h0
    obtain ⟨k₁, rfl⟩ := cls_of_value h hc₁ h1
    exact hnot k₀ k₁ rfl rfl
  · simp at hs

end LitTable

end Bridge
end OwlRlPr1
