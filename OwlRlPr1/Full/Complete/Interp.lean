import OwlRlPr1.Full.Complete.Apply
import OwlRlPr1.Full.Statement

/-!
# The term interpretation of a model of the rules

Given a first-order structure `M` that satisfies the rules of Tables 4-7
other than prp-key and the datatype rules of Table 8 for a set `L` of
literals, and an assignment
`β` of blank nodes, `Ctx.J` is a Direct Semantics interpretation read off
`M`:

* the object domain is the RDF terms modulo `owl:sameAs` in `M` (an
  equivalence by eq-sym and eq-trans, a congruence by eq-rep-s and eq-rep-o);
* a class `C` has the terms `x` with `T(x, rdf:type, C)`, an object property
  `P` the pairs with `T(x, P, y)`, provided `M` has the declaration triple of
  `C` or `P` (so that entities O1 does not declare are empty);
* a data property has the data values of the literals `lt` in `L` with
  `T(x, P, lt)`;
* NAMED is the whole domain, and anonymous individuals denote their blank
  nodes.

No fresh element is ever needed: OWL 2 RL has no existential in a
superclass position. The domain is terms, not elements of `M`, so an
equality `(a)J = (b)J` between named individuals is exactly a triple
`T(a, owl:sameAs, b)` in `M` (for `a ≠ b`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open Pinned.Rules

/-- The datatype rules dt-type2, dt-eq, dt-diff and dt-not-type of Table 8,
for the literals satisfying `L`. -/
structure DtOn (D : DatatypeMap) (L : Literal → Prop) (M : Structure) : Prop where
  type2 : ∀ lt dt v, L lt → dt ∈ rlDatatypes → D.value lt = some v → D.InValueSpace dt v →
    (Rules.dtType2 lt dt).Holds M
  eq : ∀ lt₁ lt₂ v, L lt₁ → L lt₂ → D.value lt₁ = some v → D.value lt₂ = some v →
    (Rules.dtEq lt₁ lt₂).Holds M
  diff : ∀ lt₁ lt₂ v₁ v₂, L lt₁ → L lt₂ → D.value lt₁ = some v₁ → D.value lt₂ = some v₂ →
    v₁ ≠ v₂ → (Rules.dtDiff lt₁ lt₂).Holds M
  notType : ∀ lt dt v, L lt → dt ∈ rlDatatypes → D.value lt = some v → D.NotInValueSpace dt v →
    (Rules.dtNotType lt dt).Holds M

/-- A model of the rules of Tables 4-7 other than prp-key and of the
datatype rules for the literals in `L`, an assignment of blank nodes, and the
extension chosen for datatypes outside NDT. prp-key is used only for keys
(`sat_hasKey` takes it as a hypothesis). -/
structure Ctx (D : DatatypeMap) where
  M : Structure
  β : BNode → M.D
  rules : T4 M ∧ T5K M ∧ T6 M ∧ T7 M
  L : Literal → Prop
  dt : DtOn D L M
  dtx : IRI → D.Val ⊕ Unit → Prop

/-- An RL datatype is rdfs:Literal or in NDT. -/
def GoodDT (D : DatatypeMap) (DT : IRI) : Prop :=
  DT ∈ rlDatatypes → DT = V.rdfsLiteral ∨ D.ndt DT = true

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- The value of an RDF term. -/
def val (n : Node) : K.M.D := K.M.nodeVal K.β n

/-- `T(s, p, o)` holds in `M`. -/
def T (s p o : Node) : Prop := K.M.T (K.val s) (K.val p) (K.val o)

/-- Every triple of a graph holds. -/
def Holds (G : Graph) : Prop := ∀ t ∈ G, K.T t.s t.p t.o

theorem holds_cons {t : Triple} {G : Graph} : K.Holds (t :: G) ↔ K.T t.s t.p t.o ∧ K.Holds G := by
  simp [Holds]

theorem holds_append {G₁ G₂ : Graph} : K.Holds (G₁ ++ G₂) ↔ K.Holds G₁ ∧ K.Holds G₂ := by
  simp only [Holds, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

theorem holds_nil : K.Holds [] := fun _ h => nomatch h

theorem t4 : T4 K.M := K.rules.1
theorem t5 : T5K K.M := K.rules.2.1
theorem t6 : T6 K.M := K.rules.2.2.1
theorem t7 : T7 K.M := K.rules.2.2.2

theorem dtType2_on {lt : Literal} {dt : IRI} {v : D.Val} (hL : K.L lt) (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hs : D.InValueSpace dt v) :
    K.M.T (K.M.const (.lit lt)) (cI K.M (.rdf "type")) (cI K.M dt) :=
  K.dt.type2 lt dt v hL hdt hv hs (fun _ => cI K.M dt) (fun _ h => nomatch h) _
    (List.mem_singleton_self _)

theorem dtEq_on {lt₁ lt₂ : Literal} {v : D.Val} (hL₁ : K.L lt₁) (hL₂ : K.L lt₂)
    (h₁ : D.value lt₁ = some v) (h₂ : D.value lt₂ = some v) :
    K.M.T (K.M.const (.lit lt₁)) (cI K.M (.owl "sameAs")) (K.M.const (.lit lt₂)) :=
  K.dt.eq lt₁ lt₂ v hL₁ hL₂ h₁ h₂ (fun _ => K.M.const (.lit lt₁)) (fun _ h => nomatch h) _
    (List.mem_singleton_self _)

theorem dtDiff_on {lt₁ lt₂ : Literal} {v₁ v₂ : D.Val} (hL₁ : K.L lt₁) (hL₂ : K.L lt₂)
    (h₁ : D.value lt₁ = some v₁) (h₂ : D.value lt₂ = some v₂) (hne : v₁ ≠ v₂) :
    K.M.T (K.M.const (.lit lt₁)) (cI K.M (.owl "differentFrom")) (K.M.const (.lit lt₂)) :=
  K.dt.diff lt₁ lt₂ v₁ v₂ hL₁ hL₂ h₁ h₂ hne (fun _ => K.M.const (.lit lt₁)) (fun _ h => nomatch h) _
    (List.mem_singleton_self _)

theorem dtNotType_on {lt : Literal} {dt : IRI} {v : D.Val} (hL : K.L lt) (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hn : D.NotInValueSpace dt v)
    (h1 : K.M.T (K.M.const (.lit lt)) (cI K.M (.rdf "type")) (cI K.M dt)) : False :=
  K.dt.notType lt dt v hL hdt hv hn (fun _ => cI K.M dt) (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩)

@[simp] theorem val_iri (i : IRI) : K.val (.iri i) = cI K.M i := rfl
@[simp] theorem val_lit (lt : Literal) : K.val (.lit lt) = K.M.const (.lit lt) := rfl

/-- The sameAs node. -/
abbrev sa : Node := R.owl "sameAs"

/-! ## Equality -/

/-- Two terms are equal in J: identical, or `owl:sameAs` in `M`. -/
def rel (n m : Node) : Prop := n = m ∨ K.T n sa m

theorem rel_refl (n : Node) : K.rel n n := Or.inl rfl

theorem rel_symm {n m : Node} (h : K.rel n m) : K.rel m n := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (eqSym_ap K.t4 h)

theorem rel_trans {n m k : Node} (h₁ : K.rel n m) (h₂ : K.rel m k) : K.rel n k := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (eqTrans_ap K.t4 h₁ h₂)

def setoid : Setoid Node where
  r := K.rel
  iseqv := ⟨K.rel_refl, K.rel_symm, K.rel_trans⟩

/-- Replacement of a subject. -/
theorem rel_s {n m p o : Node} (h : K.rel n m) (ht : K.T n p o) : K.T m p o := by
  rcases h with rfl | h
  · exact ht
  · exact eqRepS_ap K.t4 h ht

/-- Replacement of an object. -/
theorem rel_o {n m s p : Node} (h : K.rel n m) (ht : K.T s p n) : K.T s p m := by
  rcases h with rfl | h
  · exact ht
  · exact eqRepO_ap K.t4 h ht

theorem rel_s_iff {n m p o : Node} (h : K.rel n m) : K.T n p o ↔ K.T m p o :=
  ⟨K.rel_s h, K.rel_s (K.rel_symm h)⟩

theorem rel_o_iff {n m s p : Node} (h : K.rel n m) : K.T s p n ↔ K.T s p m :=
  ⟨K.rel_o h, K.rel_o (K.rel_symm h)⟩

/-- Two literals that are `owl:sameAs` in `M` have the same data value. -/
theorem lit_value_eq {lt₁ lt₂ : Literal} {v₁ v₂ : D.Val} (hL₁ : K.L lt₁) (hL₂ : K.L lt₂)
    (h₁ : D.value lt₁ = some v₁) (h₂ : D.value lt₂ = some v₂) (h : K.T (.lit lt₁) sa (.lit lt₂)) :
    v₁ = v₂ := by
  apply Classical.byContradiction
  intro hne
  exact eqDiff1_ap K.t4 h (K.dtDiff_on hL₁ hL₂ h₁ h₂ hne)

/-- Literals with the same data value are `owl:sameAs` in `M`. -/
theorem lit_sameAs {lt₁ lt₂ : Literal} {v : D.Val} (hL₁ : K.L lt₁) (hL₂ : K.L lt₂)
    (h₁ : D.value lt₁ = some v) (h₂ : D.value lt₂ = some v) : K.T (.lit lt₁) sa (.lit lt₂) :=
  K.dtEq_on hL₁ hL₂ h₁ h₂

/-! ## The interpretation -/

/-- `x ∈ (C)C`. -/
def clsN (C : IRI) (n : Node) : Prop :=
  C = V.owlThing ∨ (C ≠ V.owlNothing ∧ K.T (.iri C) R.rdfType (R.owl "Class") ∧
    K.T n R.rdfType (.iri C))

/-- `(x, y) ∈ (P)OP`. -/
def opN (P : IRI) (n m : Node) : Prop :=
  P = V.owlTopObjectProperty ∨ (P ≠ V.owlBottomObjectProperty ∧
    K.T (.iri P) R.rdfType (R.owl "ObjectProperty") ∧ K.T n (.iri P) m)

/-- The data values of `P` at `n`: those of the literals `lt` in `L` with
`T(n, P, lt)`. -/
def dvN (P : IRI) (n : Node) : D.Val ⊕ Unit → Prop
  | .inl v => ∃ lt, K.L lt ∧ D.value lt = some v ∧ K.T n (.iri P) (.lit lt)
  | .inr _ => False

/-- `(x, d) ∈ (P)DP`. -/
def dpN (P : IRI) (n : Node) (d : D.Val ⊕ Unit) : Prop :=
  P = V.owlTopDataProperty ∨ (P ≠ V.owlBottomDataProperty ∧
    K.T (.iri P) R.rdfType (R.owl "DatatypeProperty") ∧ K.dvN P n d)

theorem clsN_resp (C : IRI) {n m : Node} (h : K.rel n m) : K.clsN C n = K.clsN C m := by
  apply propext
  unfold clsN
  rw [K.rel_s_iff h]

theorem opN_resp (P : IRI) {n₁ m₁ n₂ m₂ : Node} (h₁ : K.rel n₁ n₂) (h₂ : K.rel m₁ m₂) :
    K.opN P n₁ m₁ = K.opN P n₂ m₂ := by
  apply propext
  unfold opN
  rw [K.rel_s_iff h₁, K.rel_o_iff h₂]

theorem dvN_resp (P : IRI) {n m : Node} (h : K.rel n m) (d : D.Val ⊕ Unit) :
    K.dvN P n d = K.dvN P m d := by
  apply propext
  cases d with
  | inl v => simp only [dvN, K.rel_s_iff h]
  | inr _ => exact Iff.rfl

theorem dpN_resp (P : IRI) {n m : Node} (h : K.rel n m) (d : D.Val ⊕ Unit) :
    K.dpN P n d = K.dpN P m d := by
  unfold dpN; rw [K.dvN_resp P h d]

/-- The object domain. -/
abbrev Obj := Quotient K.setoid

theorem thing_ne_nothing : V.owlThing ≠ V.owlNothing := by decide
theorem top_ne_bot : V.owlTopObjectProperty ≠ V.owlBottomObjectProperty := by decide
theorem dtop_ne_dbot : V.owlTopDataProperty ≠ V.owlBottomDataProperty := by decide

/-- The interpretation J. -/
def J : Interp D where
  Obj := K.Obj
  Extra := Unit
  obj_ne := ⟨Quotient.mk _ R.rdfType⟩
  dat_ne := ⟨.inr ()⟩
  cls C := Quotient.lift (K.clsN C) (fun _ _ h => K.clsN_resp C h)
  op P := Quotient.lift₂ (K.opN P) (fun _ _ _ _ h₁ h₂ => K.opN_resp P h₁ h₂)
  dp P x d := Quotient.lift (fun n => K.dpN P n d) (fun _ _ h => K.dpN_resp P h d) x
  ind := fun
    | .named a => Quotient.mk _ (.iri a)
    | .anon x => Quotient.mk _ (.bnode (.anon x))
  dtx := K.dtx
  named := fun _ => True
  named_ok := fun _ => trivial
  cls_thing := by
    intro x
    induction x using Quotient.inductionOn
    exact Or.inl rfl
  cls_nothing := by
    intro x
    induction x using Quotient.inductionOn
    rintro (h | ⟨h, -⟩)
    · exact thing_ne_nothing h.symm
    · exact h rfl
  op_top := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Or.inl rfl
  op_bot := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rintro (h | ⟨h, -⟩)
    · exact top_ne_bot h.symm
    · exact h rfl
  dp_top := by
    intro x y
    induction x using Quotient.inductionOn
    exact Or.inl rfl
  dp_bot := by
    intro x y
    induction x using Quotient.inductionOn
    rintro (h | ⟨h, -⟩)
    · exact dtop_ne_dbot h.symm
    · exact h rfl
  litDefault := fun _ => .inr ()

/-- The element of a term. -/
def q (n : Node) : K.J.Obj := Quotient.mk K.setoid n

theorem q_surj (x : K.J.Obj) : ∃ n, x = K.q n := by
  induction x using Quotient.inductionOn with
  | h n => exact ⟨n, rfl⟩

theorem q_eq {n m : Node} : K.q n = K.q m ↔ K.rel n m :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[simp] theorem cls_q (C : IRI) (n : Node) : K.J.cls C (K.q n) ↔ K.clsN C n := Iff.rfl
@[simp] theorem op_q (P : IRI) (n m : Node) : K.J.op P (K.q n) (K.q m) ↔ K.opN P n m := Iff.rfl
@[simp] theorem dp_q (P : IRI) (n : Node) (d : D.Val ⊕ Unit) :
    K.J.dp P (K.q n) d ↔ K.dpN P n d := Iff.rfl
@[simp] theorem ind_named (a : IRI) : K.J.ind (.named a) = K.q (.iri a) := rfl
theorem ind_node (a : Individual) : K.J.ind a = K.q a.node := by
  cases a <;> rfl
@[simp] theorem named_J (x : K.J.Obj) : K.J.named x := trivial

theorem lit_J {lt : Literal} {v : D.Val} (h : D.value lt = some v) : K.J.lit lt = .inl v := by
  simp [Interp.lit, h]

/-! ## Good vocabulary -/

/-- A class with its declaration triple in `M`, or a built-in class. -/
def GoodClass (C : IRI) : Prop :=
  C = V.owlThing ∨ C = V.owlNothing ∨ K.T (.iri C) R.rdfType (R.owl "Class")

/-- An object property other than top and bottom, with its declaration triple. -/
def GoodOP (P : IRI) : Prop :=
  P ≠ V.owlTopObjectProperty ∧ P ≠ V.owlBottomObjectProperty ∧
    K.T (.iri P) R.rdfType (R.owl "ObjectProperty")

/-- A data property other than top and bottom, with its declaration triple. -/
def GoodDP (P : IRI) : Prop :=
  P ≠ V.owlTopDataProperty ∧ P ≠ V.owlBottomDataProperty ∧
    K.T (.iri P) R.rdfType (R.owl "DatatypeProperty")

def GoodUse : Use → Prop
  | (C, .cls) => K.GoodClass C
  | (P, .objectProperty) => K.GoodOP P
  | (P, .dataProperty) => K.GoodDP P
  | (DT, .datatype) => GoodDT D DT
  | _ => True

theorem clsN_iff {C : IRI} (hC : K.GoodClass C) (hT : C ≠ V.owlThing) (n : Node) :
    K.clsN C n ↔ C ≠ V.owlNothing ∧ K.T n R.rdfType (.iri C) := by
  unfold clsN
  constructor
  · rintro (h | ⟨h1, -, h3⟩)
    · exact absurd h hT
    · exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    rcases hC with h | h | h
    · exact absurd h hT
    · exact absurd h h1
    · exact Or.inr ⟨h1, h, h2⟩

theorem opN_iff {P : IRI} (hP : K.GoodOP P) (n m : Node) : K.opN P n m ↔ K.T n (.iri P) m := by
  unfold opN
  constructor
  · rintro (h | ⟨-, -, h⟩)
    · exact absurd h hP.1
    · exact h
  · intro h; exact Or.inr ⟨hP.2.1, hP.2.2, h⟩

theorem dpN_iff {P : IRI} (hP : K.GoodDP P) (n : Node) (d : D.Val ⊕ Unit) :
    K.dpN P n d ↔ K.dvN P n d := by
  unfold dpN
  constructor
  · rintro (h | ⟨-, -, h⟩)
    · exact absurd h hP.1
    · exact h
  · intro h; exact Or.inr ⟨hP.2.1, hP.2.2, h⟩

/-- `(x, (lt)LT) ∈ (P)DP` is the triple `T(x, P, lt)`. -/
theorem dp_lit_iff {P : IRI} (hP : K.GoodDP P) {lt : Literal} {v : D.Val} (hL : K.L lt)
    (hv : D.value lt = some v) (n : Node) :
    K.J.dp P (K.q n) (.inl v) ↔ K.T n (.iri P) (.lit lt) := by
  show K.dpN P n (.inl v) ↔ _
  rw [K.dpN_iff hP]
  constructor
  · rintro ⟨lt', hL', hv', h⟩
    exact K.rel_o (Or.inr (K.lit_sameAs hL' hL hv' hv)) h
  · intro h; exact ⟨lt, hL, hv, h⟩

theorem dp_inr {P : IRI} (hP : K.GoodDP P) (n : Node) (u : K.J.Extra) :
    ¬ K.J.dp P (K.q n) (.inr u) := by
  show ¬ K.dpN P n (.inr u)
  rw [K.dpN_iff hP]; exact id

/-- Every data value of a good data property comes from a literal. -/
theorem dp_cases {P : IRI} (hP : K.GoodDP P) {n : Node} {d : D.Val ⊕ Unit} (h : K.J.dp P (K.q n) d) :
    ∃ lt v, d = .inl v ∧ K.L lt ∧ D.value lt = some v ∧ K.T n (.iri P) (.lit lt) := by
  change K.dpN P n d at h
  rw [K.dpN_iff hP] at h
  cases d with
  | inl v =>
    obtain ⟨lt, hL, hv, h⟩ := h
    exact ⟨lt, v, rfl, hL, hv, h⟩
  | inr _ => exact h.elim

/-! ## Object property expressions -/

/-- `(x, y) ∈ (OPE)OP` is `T(x, T(OPE), y)`, for the main node of `T(OPE)`
(prp-inv1 and prp-inv2 for an inverse). -/
theorem ope_iff {P : OPE} {p : List Nat} (hP : K.GoodOP P.name) (hG : K.Holds (P.toRDF p).2)
    (n m : Node) : K.J.ope P (K.q n) (K.q m) ↔ K.T n (P.toRDF p).1 m := by
  cases P with
  | op P =>
    show K.opN P n m ↔ _
    exact K.opN_iff hP n m
  | inv P =>
    show K.opN P m n ↔ K.T n (.bnode (.gen p)) m
    rw [K.opN_iff (P := P) hP]
    have hi : K.T (.bnode (.gen p)) (R.owl "inverseOf") (.iri P) :=
      hG _ (List.mem_singleton_self _)
    exact ⟨fun h => prpInv2_ap K.t5 hi h, fun h => prpInv1_ap K.t5 hi h⟩

theorem ope_q_iff {P : OPE} {p : List Nat} (hP : K.GoodOP P.name) (hG : K.Holds (P.toRDF p).2)
    (x y : K.J.Obj) : K.J.ope P x y ↔ ∃ n m, x = K.q n ∧ y = K.q m ∧ K.T n (P.toRDF p).1 m := by
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  rw [K.ope_iff hP hG]
  constructor
  · intro h; exact ⟨n, m, rfl, rfl, h⟩
  · rintro ⟨n', m', h1, h2, h⟩
    exact K.rel_o (K.q_eq.1 h2.symm) (K.rel_s (K.q_eq.1 h1.symm) h)

/-! ## Sequences -/

/-- The triples of `T(SEQ ...)` hold: so do the elements' triples, and the
list is a `LIST` in `M`. -/
theorem seq_holds (q : List Nat) :
    ∀ (j : Nat) (els : List (Node × Graph)), K.Holds (seqRDF q j els).2 →
      (∀ e ∈ els, K.Holds e.2) ∧
      (els ≠ [] → ListSem K.M (K.val (seqRDF q j els).1) (els.map fun e => K.val e.1))
  | _, [] => fun _ => ⟨fun _ h => (nomatch h), fun h => absurd rfl h⟩
  | j, (n, g) :: rest => by
    intro h
    simp only [seqRDF] at h
    rw [K.holds_append, K.holds_cons, K.holds_cons] at h
    obtain ⟨hg, hf, hr, hrest⟩ := h
    have ih := seq_holds q (j + 1) rest hrest
    refine ⟨?_, fun _ => ?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hg
      · exact ih.1 e he
    · cases rest with
      | nil => exact ⟨hf, hr⟩
      | cons e' rest' =>
        have := ih.2 (List.cons_ne_nil _ _)
        simp only [List.map_cons, ListSem]
        exact ⟨hf, _, hr, by simpa using this⟩

end Ctx

end Complete
end Full
end OwlRlPr1
