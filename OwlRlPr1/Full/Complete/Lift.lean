import OwlRlPr1.Full.Complete.Theorem

/-!
# Fresh elements for the named individuals outside O1

The guarded rule set fires prp-key only on terms typed
`owl:NamedIndividual`, while NAMED has to contain "(a)I ... for each named
individual a ∈ VI" (Direct Semantics §2.2), for every IRI a. In the term
interpretation an IRI that is not typed `owl:NamedIndividual` in `M` still
denotes its own term, which may sit in a key class next to another term
with the same key values; the key would then fail in J. Such an IRI is not a
named individual of O1 (O1 declares its named individuals), so it can
denote anything.

`lift I nm keep` is `I` with one fresh, isolated element `.inr a` for every
IRI `a` outside `keep`: a named individual `a` denotes `.inl (a)I` if `keep
a` and `.inr a` otherwise, a fresh element belongs only to owl:Thing and is
related only by the top properties, and NAMED is `nm` on the old elements
together with every fresh one.

* `ext_inl`: on an old element the lift agrees with `I` on every class
  expression whose named individuals are kept and that uses no top or bottom
  property (`Ok`), as in OWL 2 RL.
* `sub_inr`: a fresh element is in no RL subclass expression.
* `sat_lift`: every RL axiom other than a key that holds in `I` holds in the
  lift.
* `unlift_pr1`: a PR1 assertion that holds in the lift holds in `I`.

Keys are handled in `Complete/Guarded.lean`, where NAMED and `keep` are
fixed.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

/-! ## Counting over a sum -/

theorem lefts_of {α β : Type} :
    ∀ (l : List (α ⊕ β)), (∀ y ∈ l, ∃ a, y = .inl a) → ∃ l' : List α, l = l'.map .inl
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
    obtain ⟨a, rfl⟩ := h y (List.mem_cons_self ..)
    obtain ⟨l', rfl⟩ := lefts_of l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨a :: l', rfl⟩

theorem nodup_map_inl {α β : Type} {l : List α} :
    (l.map (Sum.inl (β := β))).Nodup ↔ l.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  constructor
  · exact fun h => h.imp fun hne heq => hne (by rw [heq])
  · exact fun h => h.imp fun hne heq => hne (Sum.inl.inj heq)

theorem atLeast_inl {α β : Type} {n : Nat} {Q : α ⊕ β → Prop} (h : ∀ b, ¬ Q (.inr b)) :
    AtLeast n Q ↔ AtLeast n (fun a => Q (.inl a)) := by
  constructor
  · rintro ⟨l, hl, hnd, hQ⟩
    obtain ⟨l', rfl⟩ := lefts_of l (fun y hy => by
      cases y with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact absurd (hQ _ hy) (h b))
    refine ⟨l', by simpa using hl, nodup_map_inl.1 hnd, fun a ha => hQ _ (List.mem_map_of_mem ha)⟩
  · rintro ⟨l, hl, hnd, hQ⟩
    refine ⟨l.map .inl, by simpa using hl, nodup_map_inl.2 hnd, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact hQ a ha

theorem atMost_inl {α β : Type} {n : Nat} {Q : α ⊕ β → Prop} (h : ∀ b, ¬ Q (.inr b)) :
    AtMost n Q ↔ AtMost n (fun a => Q (.inl a)) := by
  constructor
  · intro hm l hnd hQ
    have := hm (l.map .inl) (nodup_map_inl.2 hnd) (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact hQ a ha)
    simpa using this
  · intro hm l hnd hQ
    obtain ⟨l', rfl⟩ := lefts_of l (fun y hy => by
      cases y with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact absurd (hQ _ hy) (h b))
    have := hm l' (nodup_map_inl.1 hnd) (fun a ha => hQ _ (List.mem_map_of_mem ha))
    simpa using this

theorem exactly_inl {α β : Type} {n : Nat} {Q : α ⊕ β → Prop} (h : ∀ b, ¬ Q (.inr b)) :
    Exactly n Q ↔ Exactly n (fun a => Q (.inl a)) :=
  and_congr (atLeast_inl h) (atMost_inl h)

theorem atLeast_congr {α : Type} {n : Nat} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    AtLeast n P ↔ AtLeast n Q := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

theorem atMost_congr {α : Type} {n : Nat} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    AtMost n P ↔ AtMost n Q := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

theorem exactly_congr {α : Type} {n : Nat} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    Exactly n P ↔ Exactly n Q := by
  have : P = Q := funext fun a => propext (h a)
  rw [this]

/-! ## The lifted interpretation -/

section Lift
variable {D : DatatypeMap} (I : Interp D)

def liftCls (C : IRI) : I.Obj ⊕ IRI → Prop
  | .inl x => I.cls C x
  | .inr _ => C = V.owlThing

def liftOp (P : IRI) : I.Obj ⊕ IRI → I.Obj ⊕ IRI → Prop
  | .inl x, .inl y => I.op P x y
  | .inl _, .inr _ => P = V.owlTopObjectProperty
  | .inr _, _ => P = V.owlTopObjectProperty

def liftDp (P : IRI) : I.Obj ⊕ IRI → D.Val ⊕ I.Extra → Prop
  | .inl x, d => I.dp P x d
  | .inr _, _ => P = V.owlTopDataProperty

def liftNamed (nm : I.Obj → Prop) : I.Obj ⊕ IRI → Prop
  | .inl x => nm x
  | .inr _ => True

open Classical in
noncomputable def liftInd (keep : IRI → Prop) : Individual → I.Obj ⊕ IRI
  | .named a => if keep a then .inl (I.ind (.named a)) else .inr a
  | .anon x => .inl (I.ind (.anon x))

theorem liftInd_named_of {keep : IRI → Prop} {a : IRI} (h : keep a) :
    liftInd I keep (.named a) = .inl (I.ind (.named a)) := by
  simp [liftInd, h]

theorem liftInd_named_not {keep : IRI → Prop} {a : IRI} (h : ¬ keep a) :
    liftInd I keep (.named a) = .inr a := by
  simp [liftInd, h]

/-- `I` with a fresh element `.inr a` for each IRI `a` outside `keep`. -/
@[reducible] noncomputable def lift (nm : I.Obj → Prop) (keep : IRI → Prop)
    (hnm : ∀ a, keep a → nm (I.ind (.named a))) : Interp D where
  Obj := I.Obj ⊕ IRI
  Extra := I.Extra
  obj_ne := ⟨.inl (Classical.choice I.obj_ne)⟩
  dat_ne := I.dat_ne
  cls := liftCls I
  op := liftOp I
  dp := liftDp I
  ind := liftInd I keep
  dtx := I.dtx
  named := liftNamed I nm
  named_ok := by
    intro a
    by_cases h : keep a
    · rw [liftInd_named_of I h]; exact hnm a h
    · rw [liftInd_named_not I h]; trivial
  cls_thing := by
    intro x; cases x with
    | inl x => exact I.cls_thing x
    | inr _ => rfl
  cls_nothing := by
    intro x; cases x with
    | inl x => exact I.cls_nothing x
    | inr _ => exact fun h => (show V.owlNothing ≠ V.owlThing by decide) h
  op_top := by
    intro x y; cases x <;> cases y
    · exact I.op_top _ _
    all_goals rfl
  op_bot := by
    intro x y; cases x <;> cases y
    · exact I.op_bot _ _
    all_goals exact fun h => (show V.owlBottomObjectProperty ≠ V.owlTopObjectProperty by decide) h
  dp_top := by
    intro x y; cases x
    · exact I.dp_top _ _
    · rfl
  dp_bot := by
    intro x y; cases x
    · exact I.dp_bot _ _
    · exact fun h => (show V.owlBottomDataProperty ≠ V.owlTopDataProperty by decide) h
  litDefault := I.litDefault

variable (nm : I.Obj → Prop) (keep : IRI → Prop) (hnm : ∀ a, keep a → nm (I.ind (.named a)))

local notation "L" => lift I nm keep hnm

/-- What the lift needs of a use: a named individual is kept, and no top or
bottom property occurs (Profiles §4.2.1, `rlExcludedProperties`). -/
def Ok (u : Use) : Prop :=
  (u.2 = .individual → keep u.1) ∧
    ((u.2 = .objectProperty ∨ u.2 = .dataProperty) → u.1 ∉ rlExcludedProperties)

theorem ok_op {P : OPE} (h : ∀ u ∈ P.uses, Ok keep u) : P.name ≠ V.owlTopObjectProperty := by
  have := (h _ (List.mem_singleton_self _)).2 (Or.inl rfl)
  intro he; exact this (by rw [he]; simp [rlExcludedProperties])

theorem ok_dp {P : IRI} (h : Ok keep (P, .dataProperty)) : P ≠ V.owlTopDataProperty := by
  have := h.2 (Or.inr rfl)
  intro he; exact this (by rw [he]; simp [rlExcludedProperties])

theorem ok_dp' {P : IRI} (h : Ok keep (P, .dataProperty)) : P ≠ V.owlBottomDataProperty := by
  have := h.2 (Or.inr rfl)
  intro he; exact this (by rw [he]; simp [rlExcludedProperties])

@[simp] theorem lift_cls_inl (C : IRI) (x : I.Obj) : (L).cls C (.inl x) ↔ I.cls C x := Iff.rfl
@[simp] theorem lift_cls_inr (C : IRI) (e : IRI) : (L).cls C (.inr e) ↔ C = V.owlThing := Iff.rfl
@[simp] theorem lift_dp_inl (P : IRI) (x : I.Obj) (d : D.Val ⊕ I.Extra) :
    (L).dp P (.inl x) d ↔ I.dp P x d := Iff.rfl
@[simp] theorem lift_dp_inr (P : IRI) (e : IRI) (d : D.Val ⊕ I.Extra) :
    (L).dp P (.inr e) d ↔ P = V.owlTopDataProperty := Iff.rfl
@[simp] theorem lift_named_inl (x : I.Obj) : (L).named (.inl x) ↔ nm x := Iff.rfl

theorem lift_ope_inl (P : OPE) (x y : I.Obj) : (L).ope P (.inl x) (.inl y) ↔ I.ope P x y := by
  cases P <;> exact Iff.rfl

theorem lift_ope_inr_l {P : OPE} (hP : P.name ≠ V.owlTopObjectProperty) (e : IRI)
    (y : (L).Obj) : ¬ (L).ope P (.inr e) y := by
  cases P with
  | op _ => cases y <;> exact hP
  | inv _ => cases y <;> exact hP

theorem lift_ope_inr_r {P : OPE} (hP : P.name ≠ V.owlTopObjectProperty) (x : (L).Obj)
    (e : IRI) : ¬ (L).ope P x (.inr e) := by
  cases P with
  | op _ => cases x <;> exact hP
  | inv _ => cases x <;> exact hP

/-- An edge of a property other than the top property joins two old
elements. -/
theorem lift_ope_cases {P : OPE} (hP : P.name ≠ V.owlTopObjectProperty) {x y : (L).Obj}
    (h : (L).ope P x y) : ∃ x' y', x = .inl x' ∧ y = .inl y' ∧ I.ope P x' y' := by
  cases x with
  | inr e => exact absurd h (lift_ope_inr_l I nm keep hnm hP e y)
  | inl x' =>
    cases y with
    | inr e => exact absurd h (lift_ope_inr_r I nm keep hnm hP _ e)
    | inl y' => exact ⟨x', y', rfl, rfl, (lift_ope_inl I nm keep hnm P x' y').1 h⟩

theorem lift_dp_cases {P : IRI} (hP : P ≠ V.owlTopDataProperty) {x : (L).Obj}
    {d : D.Val ⊕ I.Extra} (h : (L).dp P x d) : ∃ x', x = .inl x' ∧ I.dp P x' d := by
  cases x with
  | inr e => exact absurd h hP
  | inl x' => exact ⟨x', rfl, h⟩

theorem lift_ind (a : Individual) (h : ∀ u ∈ a.uses, Ok keep u) :
    (L).ind a = .inl (I.ind a) := by
  cases a with
  | named i =>
    exact liftInd_named_of I ((h _ (List.mem_singleton_self _)).1 rfl)
  | anon x => rfl

theorem lift_lit (lt : Literal) : (L).lit lt = I.lit lt := rfl

theorem lift_dt (DT : IRI) (d : D.Val ⊕ I.Extra) : (L).dt DT d ↔ I.dt DT d := Iff.rfl

mutual
theorem lift_dr : ∀ (DR : DataRange) (ys : List (D.Val ⊕ I.Extra)),
    DR.ext (L) ys ↔ DR.ext I ys
  | .datatype _, _ => Iff.rfl
  | .intersectionOf DRs, ys => lift_drAll DRs ys
  | .unionOf DRs, ys => lift_drAny DRs ys
  | .complementOf DR, ys => and_congr Iff.rfl (not_congr (lift_dr DR ys))
  | .oneOf _, _ => Iff.rfl
  | .datatypeRestriction _ _, _ => Iff.rfl
theorem lift_drAll : ∀ (DRs : List DataRange) (ys : List (D.Val ⊕ I.Extra)),
    DataRange.extAll (L) DRs ys ↔ DataRange.extAll I DRs ys
  | [], _ => Iff.rfl
  | DR :: DRs, ys => and_congr (lift_dr DR ys) (lift_drAll DRs ys)
theorem lift_drAny : ∀ (DRs : List DataRange) (ys : List (D.Val ⊕ I.Extra)),
    DataRange.extAny (L) DRs ys ↔ DataRange.extAny I DRs ys
  | [], _ => Iff.rfl
  | DR :: DRs, ys => or_congr (lift_dr DR ys) (lift_drAny DRs ys)
end

theorem lift_dpRel (x : I.Obj) :
    ∀ (Ps : List IRI) (ys : List (D.Val ⊕ I.Extra)), (L).dpRel (.inl x) Ps ys ↔ I.dpRel x Ps ys
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | _ :: Ps, _ :: ys => and_congr Iff.rfl (lift_dpRel x Ps ys)

/-! ## Class expressions on old elements -/

theorem ok_append {l₁ l₂ : List Use} (h : ∀ u ∈ l₁ ++ l₂, Ok keep u) :
    (∀ u ∈ l₁, Ok keep u) ∧ ∀ u ∈ l₂, Ok keep u :=
  ⟨fun u hu => h u (List.mem_append_left _ hu), fun u hu => h u (List.mem_append_right _ hu)⟩

mutual
theorem ext_inl : ∀ (CE : ClassExpr), (∀ u ∈ CE.uses, Ok keep u) → ∀ x : I.Obj,
    (CE.ext (L) (.inl x) ↔ CE.ext I x)
  | .cls _, _, _ => Iff.rfl
  | .objectIntersectionOf CEs, h, x => extAll_inl CEs h x
  | .objectUnionOf CEs, h, x => extAny_inl CEs h x
  | .objectComplementOf CE, h, x => not_congr (ext_inl CE h x)
  | .objectOneOf as, h, x => by
    show (∃ a ∈ as, Sum.inl x = (L).ind a) ↔ ∃ a ∈ as, x = I.ind a
    have hk : ∀ a ∈ as, (L).ind a = .inl (I.ind a) := fun a ha =>
      lift_ind I nm keep hnm a (fun u hu => h u (List.mem_flatMap.2 ⟨a, ha, hu⟩))
    constructor
    · rintro ⟨a, ha, he⟩
      rw [hk a ha] at he
      exact ⟨a, ha, Sum.inl.inj he⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hk a ha).symm⟩
  | .objectSomeValuesFrom P CE, h, x => by
    have h' := ok_append keep h
    have hP := ok_op keep h'.1
    show (∃ y, (L).ope P (.inl x) y ∧ CE.ext (L) y) ↔ ∃ y, I.ope P x y ∧ CE.ext I y
    rw [Sum.exists]
    constructor
    · rintro (⟨y, h1, h2⟩ | ⟨e, h1, -⟩)
      · exact ⟨y, (lift_ope_inl I nm keep hnm P x y).1 h1, (ext_inl CE h'.2 y).1 h2⟩
      · exact absurd h1 (lift_ope_inr_r I nm keep hnm hP _ e)
    · rintro ⟨y, h1, h2⟩
      exact Or.inl ⟨y, (lift_ope_inl I nm keep hnm P x y).2 h1, (ext_inl CE h'.2 y).2 h2⟩
  | .objectAllValuesFrom P CE, h, x => by
    have h' := ok_append keep h
    have hP := ok_op keep h'.1
    show (∀ y, (L).ope P (.inl x) y → CE.ext (L) y) ↔ ∀ y, I.ope P x y → CE.ext I y
    rw [Sum.forall]
    constructor
    · intro hh y hy
      exact (ext_inl CE h'.2 y).1 (hh.1 y ((lift_ope_inl I nm keep hnm P x y).2 hy))
    · intro hh
      refine ⟨fun y hy => (ext_inl CE h'.2 y).2 (hh y ((lift_ope_inl I nm keep hnm P x y).1 hy)),
        fun e he => absurd he (lift_ope_inr_r I nm keep hnm hP _ e)⟩
  | .objectHasValue P a, h, x => by
    have h' := ok_append keep h
    show (L).ope P (.inl x) ((L).ind a) ↔ I.ope P x (I.ind a)
    rw [lift_ind I nm keep hnm a h'.2]
    exact lift_ope_inl I nm keep hnm P x _
  | .objectHasSelf P, _, x => lift_ope_inl I nm keep hnm P x x
  | .objectMinCardinality n P, h, x => by
    have hP := ok_op keep h
    show AtLeast n (fun y => (L).ope P (.inl x) y) ↔ AtLeast n (fun y => I.ope P x y)
    rw [atLeast_inl (fun e => lift_ope_inr_r I nm keep hnm hP _ e)]
    exact atLeast_congr fun y => lift_ope_inl I nm keep hnm P x y
  | .objectMaxCardinality n P, h, x => by
    have hP := ok_op keep h
    show AtMost n (fun y => (L).ope P (.inl x) y) ↔ AtMost n (fun y => I.ope P x y)
    rw [atMost_inl (fun e => lift_ope_inr_r I nm keep hnm hP _ e)]
    exact atMost_congr fun y => lift_ope_inl I nm keep hnm P x y
  | .objectExactCardinality n P, h, x => by
    have hP := ok_op keep h
    show Exactly n (fun y => (L).ope P (.inl x) y) ↔ Exactly n (fun y => I.ope P x y)
    rw [exactly_inl (fun e => lift_ope_inr_r I nm keep hnm hP _ e)]
    exact exactly_congr fun y => lift_ope_inl I nm keep hnm P x y
  | .objectMinCardinalityQ n P CE, h, x => by
    have h' := ok_append keep h
    have hP := ok_op keep h'.1
    show AtLeast n (fun y => (L).ope P (.inl x) y ∧ CE.ext (L) y) ↔
      AtLeast n (fun y => I.ope P x y ∧ CE.ext I y)
    rw [atLeast_inl (fun e he => lift_ope_inr_r I nm keep hnm hP _ e he.1)]
    exact atLeast_congr fun y => and_congr (lift_ope_inl I nm keep hnm P x y) (ext_inl CE h'.2 y)
  | .objectMaxCardinalityQ n P CE, h, x => by
    have h' := ok_append keep h
    have hP := ok_op keep h'.1
    show AtMost n (fun y => (L).ope P (.inl x) y ∧ CE.ext (L) y) ↔
      AtMost n (fun y => I.ope P x y ∧ CE.ext I y)
    rw [atMost_inl (fun e he => lift_ope_inr_r I nm keep hnm hP _ e he.1)]
    exact atMost_congr fun y => and_congr (lift_ope_inl I nm keep hnm P x y) (ext_inl CE h'.2 y)
  | .objectExactCardinalityQ n P CE, h, x => by
    have h' := ok_append keep h
    have hP := ok_op keep h'.1
    show Exactly n (fun y => (L).ope P (.inl x) y ∧ CE.ext (L) y) ↔
      Exactly n (fun y => I.ope P x y ∧ CE.ext I y)
    rw [exactly_inl (fun e he => lift_ope_inr_r I nm keep hnm hP _ e he.1)]
    exact exactly_congr fun y => and_congr (lift_ope_inl I nm keep hnm P x y) (ext_inl CE h'.2 y)
  | .dataSomeValuesFrom Ps DR, _, x => by
    show (∃ ys, (L).dpRel (.inl x) Ps ys ∧ DR.ext (L) ys) ↔ ∃ ys, I.dpRel x Ps ys ∧ DR.ext I ys
    exact exists_congr fun ys => and_congr (lift_dpRel I nm keep hnm x Ps ys) (lift_dr I nm keep hnm DR ys)
  | .dataAllValuesFrom Ps DR, _, x => by
    show (∀ ys, (L).dpRel (.inl x) Ps ys → DR.ext (L) ys) ↔ ∀ ys, I.dpRel x Ps ys → DR.ext I ys
    exact forall_congr' fun ys => imp_congr (lift_dpRel I nm keep hnm x Ps ys) (lift_dr I nm keep hnm DR ys)
  | .dataHasValue _ _, _, _ => Iff.rfl
  | .dataMinCardinality _ _, _, _ => Iff.rfl
  | .dataMaxCardinality _ _, _, _ => Iff.rfl
  | .dataExactCardinality _ _, _, _ => Iff.rfl
  | .dataMinCardinalityQ n P DR, _, x => by
    show AtLeast n (fun y => I.dp P x y ∧ DR.ext (L) [y]) ↔ AtLeast n (fun y => I.dp P x y ∧ DR.ext I [y])
    exact atLeast_congr fun y => and_congr Iff.rfl (lift_dr I nm keep hnm DR [y])
  | .dataMaxCardinalityQ n P DR, _, x => by
    show AtMost n (fun y => I.dp P x y ∧ DR.ext (L) [y]) ↔ AtMost n (fun y => I.dp P x y ∧ DR.ext I [y])
    exact atMost_congr fun y => and_congr Iff.rfl (lift_dr I nm keep hnm DR [y])
  | .dataExactCardinalityQ n P DR, _, x => by
    show Exactly n (fun y => I.dp P x y ∧ DR.ext (L) [y]) ↔ Exactly n (fun y => I.dp P x y ∧ DR.ext I [y])
    exact exactly_congr fun y => and_congr Iff.rfl (lift_dr I nm keep hnm DR [y])
theorem extAll_inl : ∀ (CEs : List ClassExpr), (∀ u ∈ ClassExpr.usesL CEs, Ok keep u) →
    ∀ x : I.Obj, (ClassExpr.extAll (L) CEs (.inl x) ↔ ClassExpr.extAll I CEs x)
  | [], _, _ => Iff.rfl
  | CE :: CEs, h, x => by
    have h' := ok_append keep h
    exact and_congr (ext_inl CE h'.1 x) (extAll_inl CEs h'.2 x)
theorem extAny_inl : ∀ (CEs : List ClassExpr), (∀ u ∈ ClassExpr.usesL CEs, Ok keep u) →
    ∀ x : I.Obj, (ClassExpr.extAny (L) CEs (.inl x) ↔ ClassExpr.extAny I CEs x)
  | [], _, _ => Iff.rfl
  | CE :: CEs, h, x => by
    have h' := ok_append keep h
    exact or_congr (ext_inl CE h'.1 x) (extAny_inl CEs h'.2 x)
end

/-! ## Fresh elements and RL subclass expressions -/

mutual
theorem sub_inr : ∀ (CE : ClassExpr), CE.isSub = true → CE.wf = true →
    (∀ u ∈ CE.uses, Ok keep u) → ∀ e : IRI, ¬ CE.ext (L) (.inr e)
  | .cls C, hs, _, _, e => by
    simp only [ClassExpr.isSub, bne_iff_ne, ne_eq] at hs
    exact fun h => hs h
  | .objectIntersectionOf CEs, hs, hw, h, e => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    intro hx
    cases CEs with
    | nil => simp at hw
    | cons CE CEs =>
      simp only [ClassExpr.isSubAll, ClassExpr.wfAll, Bool.and_eq_true] at hs hw
      have h' := ok_append keep h
      exact sub_inr CE hs.1 hw.2.1 h'.1 e hx.1
  | .objectUnionOf CEs, hs, hw, h, e => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact subAny_inr CEs hs hw.2 h e
  | .objectOneOf as, _, _, h, e => by
    rintro ⟨a, ha, he⟩
    rw [lift_ind I nm keep hnm a (fun u hu => h u (List.mem_flatMap.2 ⟨a, ha, hu⟩))] at he
    exact nomatch he
  | .objectSomeValuesFrom P _, _, _, h, e => by
    have hP := ok_op keep (ok_append keep h).1
    rintro ⟨y, hy, -⟩
    exact lift_ope_inr_l I nm keep hnm hP e y hy
  | .objectHasValue P _, _, _, h, e => by
    have hP := ok_op keep (ok_append keep h).1
    exact lift_ope_inr_l I nm keep hnm hP e _
  | .dataSomeValuesFrom Ps _, _, hw, h, e => by
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    rintro ⟨ys, hys, -⟩
    cases Ps with
    | nil => simp at hw
    | cons P Ps =>
      cases ys with
      | nil => exact hys
      | cons y ys =>
        have hP := ok_dp keep (P := P) (h _ (by simp [ClassExpr.uses]))
        exact hP hys.1
  | .dataHasValue P _, _, _, h, e => by
    have hP := ok_dp keep (P := P) (h _ (by simp [ClassExpr.uses]))
    exact fun hx => hP hx
  | .objectComplementOf _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectAllValuesFrom _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectHasSelf _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMinCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMaxCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectExactCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMinCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMaxCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectExactCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataAllValuesFrom _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMinCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMaxCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataExactCardinality _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMinCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMaxCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataExactCardinalityQ _ _ _, hs, _, _, _ => by simp [ClassExpr.isSub] at hs
theorem subAny_inr : ∀ (CEs : List ClassExpr), ClassExpr.isSubAll CEs = true →
    ClassExpr.wfAll CEs = true → (∀ u ∈ ClassExpr.usesL CEs, Ok keep u) → ∀ e : IRI,
    ¬ ClassExpr.extAny (L) CEs (.inr e)
  | [], _, _, _, _ => fun h => h
  | CE :: CEs, hs, hw, h, e => by
    simp only [ClassExpr.isSubAll, ClassExpr.wfAll, Bool.and_eq_true] at hs hw
    have h' := ok_append keep h
    rintro (hx | hx)
    · exact sub_inr CE hs.1 hw.1 h'.1 e hx
    · exact subAny_inr CEs hs.2 hw.2 h'.2 e hx
end

/-- Every element of a list of RL subclass expressions misses a fresh
element. -/
theorem subAll_inr : ∀ (CEs : List ClassExpr), ClassExpr.isSubAll CEs = true →
    ClassExpr.wfAll CEs = true → (∀ u ∈ ClassExpr.usesL CEs, Ok keep u) →
    ∀ CE ∈ CEs, ∀ e : IRI, ¬ CE.ext (L) (.inr e)
  | [], _, _, _, _, h, _ => nomatch h
  | CE :: CEs, hs, hw, h, CE', hm, e => by
    simp only [ClassExpr.isSubAll, ClassExpr.wfAll, Bool.and_eq_true] at hs hw
    have h' := ok_append keep h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sub_inr I nm keep hnm CE' hs.1 hw.1 h'.1 e
    · exact subAll_inr CEs hs.2 hw.2 h'.2 CE' hm e

theorem usesL_mem {CEs : List ClassExpr} {CE : ClassExpr} (hm : CE ∈ CEs) {u : Use}
    (hu : u ∈ CE.uses) : u ∈ ClassExpr.usesL CEs := by
  induction CEs with
  | nil => exact nomatch hm
  | cons CE' CEs ih =>
    simp only [ClassExpr.usesL, List.mem_append]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Or.inl hu
    · exact Or.inr (ih hm)

theorem wfAll_mem {CEs : List ClassExpr} {CE : ClassExpr} (hm : CE ∈ CEs)
    (hw : ClassExpr.wfAll CEs = true) : CE.wf = true := by
  induction CEs with
  | nil => exact nomatch hm
  | cons CE' CEs ih =>
    simp only [ClassExpr.wfAll, Bool.and_eq_true] at hw
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hw.1
    · exact ih hm hw.2

theorem isSubAll_mem {CEs : List ClassExpr} {CE : ClassExpr} (hm : CE ∈ CEs)
    (hs : ClassExpr.isSubAll CEs = true) : CE.isSub = true := by
  induction CEs with
  | nil => exact nomatch hm
  | cons CE' CEs ih =>
    simp only [ClassExpr.isSubAll, Bool.and_eq_true] at hs
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hs.1
    · exact ih hm hs.2

theorem isSuperAll_mem {CEs : List ClassExpr} {CE : ClassExpr} (hm : CE ∈ CEs)
    (hs : ClassExpr.isSuperAll CEs = true) : CE.isSuper = true := by
  induction CEs with
  | nil => exact nomatch hm
  | cons CE' CEs ih =>
    simp only [ClassExpr.isSuperAll, Bool.and_eq_true] at hs
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hs.1
    · exact ih hm hs.2

/-! ## Chains -/

theorem chain_lift : ∀ (ch : List OPE), (∀ P ∈ ch, P.name ≠ V.owlTopObjectProperty) →
    ∀ (x : I.Obj) (z : (L).Obj), (L).chain ch (.inl x) z → ∃ z', z = .inl z' ∧ I.chain ch x z'
  | [], _, x, z, h => ⟨x, h.symm, rfl⟩
  | P :: ch, hP, x, z, h => by
    obtain ⟨y, h1, h2⟩ := h
    obtain ⟨x', y', hx, rfl, h1'⟩ := lift_ope_cases I nm keep hnm (hP P (List.mem_cons_self ..)) h1
    cases hx
    obtain ⟨z', rfl, h2'⟩ := chain_lift ch (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) y' z h2
    exact ⟨z', rfl, y', h1', h2'⟩

theorem chain_inr {P : OPE} {ch : List OPE} (hP : P.name ≠ V.owlTopObjectProperty) (e : IRI)
    (z : (L).Obj) : ¬ (L).chain (P :: ch) (.inr e) z := by
  rintro ⟨y, h1, -⟩
  exact lift_ope_inr_l I nm keep hnm hP e y h1

/-! ## Axioms -/

theorem ok_flatMap_op {Ps : List OPE} (h : ∀ u ∈ Ps.flatMap OPE.uses, Ok keep u) :
    ∀ P ∈ Ps, P.name ≠ V.owlTopObjectProperty :=
  fun P hP => ok_op keep (fun u hu => h u (List.mem_flatMap.2 ⟨P, hP, hu⟩))

theorem ok_dpUses {Ps : List IRI} (h : ∀ u ∈ dpUses Ps, Ok keep u) :
    ∀ P ∈ Ps, P ≠ V.owlTopDataProperty :=
  fun P hP => ok_dp keep (h _ (List.mem_map.2 ⟨P, hP, rfl⟩))

theorem ok_inds {as : List Individual} (h : ∀ u ∈ as.flatMap Individual.uses, Ok keep u) :
    ∀ a ∈ as, (L).ind a = .inl (I.ind a) :=
  fun a ha => lift_ind I nm keep hnm a (fun u hu => h u (List.mem_flatMap.2 ⟨a, ha, hu⟩))

/-- Every RL axiom other than a key that holds in `I` holds in the lift,
when its named individuals are kept and it uses no top or bottom
property. -/
theorem sat_lift {ax : Axiom} (hrl : ax.isRL = true) (hwf : ax.wf = true)
    (hok : ∀ u ∈ ax.uses, Ok keep u) (hnk : ∀ CE ops dps, ax ≠ .hasKey CE ops dps)
    (h : I.sat ax) : (L).sat ax := by
  cases ax with
  | declaration _ => trivial
  | subClassOf CE₁ CE₂ =>
    simp only [Axiom.isRL, Bool.and_eq_true] at hrl
    simp only [Axiom.wf, Bool.and_eq_true] at hwf
    have h' := ok_append keep hok
    intro x hx
    cases x with
    | inl x => exact (ext_inl I nm keep hnm CE₂ h'.2 x).2 (h x ((ext_inl I nm keep hnm CE₁ h'.1 x).1 hx))
    | inr e => exact absurd hx (sub_inr I nm keep hnm CE₁ hrl.1 hwf.1 h'.1 e)
  | equivalentClasses CEs =>
    simp only [Axiom.isRL] at hrl
    have hs := (ClassExpr.of_isEquivAll CEs hrl).1
    simp only [Axiom.wf, Bool.and_eq_true] at hwf
    intro j k CE CE' hj hk x
    have hm := List.mem_of_getElem? hj
    have hm' := List.mem_of_getElem? hk
    cases x with
    | inl x =>
      rw [ext_inl I nm keep hnm CE (fun u hu => hok u (usesL_mem hm hu)) x,
        ext_inl I nm keep hnm CE' (fun u hu => hok u (usesL_mem hm' hu)) x]
      exact h j k CE CE' hj hk x
    | inr e =>
      exact iff_of_false (subAll_inr I nm keep hnm CEs hs hwf.2 hok CE hm e)
        (subAll_inr I nm keep hnm CEs hs hwf.2 hok CE' hm' e)
  | disjointClasses CEs =>
    simp only [Axiom.isRL] at hrl
    simp only [Axiom.wf, Bool.and_eq_true] at hwf
    intro j k CE CE' hjk hj hk x
    have hm := List.mem_of_getElem? hj
    have hm' := List.mem_of_getElem? hk
    cases x with
    | inl x =>
      rw [ext_inl I nm keep hnm CE (fun u hu => hok u (usesL_mem hm hu)) x,
        ext_inl I nm keep hnm CE' (fun u hu => hok u (usesL_mem hm' hu)) x]
      exact h j k CE CE' hjk hj hk x
    | inr e => exact fun hx => subAll_inr I nm keep hnm CEs hrl hwf.2 hok CE hm e hx.1
  | disjointUnion => exact absurd hrl (by simp [Axiom.isRL])
  | subObjectPropertyOf P₁ P₂ =>
    have h' := ok_append keep hok
    intro x y hxy
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm (ok_op keep h'.1) hxy
    exact (lift_ope_inl I nm keep hnm P₂ x' y').2 (h x' y' h1)
  | subObjectPropertyChainOf ch P =>
    have h' := ok_append keep hok
    have hch := ok_flatMap_op keep h'.1
    simp only [Axiom.wf, decide_eq_true_eq] at hwf
    intro x y hxy
    cases x with
    | inl x =>
      obtain ⟨y', rfl, h1⟩ := chain_lift I nm keep hnm ch hch x y hxy
      exact (lift_ope_inl I nm keep hnm P x y').2 (h x y' h1)
    | inr e =>
      cases ch with
      | nil => simp at hwf
      | cons Q ch => exact absurd hxy (chain_inr I nm keep hnm (hch Q (List.mem_cons_self ..)) e y)
  | equivalentObjectProperties Ps =>
    have hP := ok_flatMap_op keep hok
    intro j k P Q hj hk x y
    have hm := List.mem_of_getElem? hj
    have hm' := List.mem_of_getElem? hk
    cases x with
    | inr e =>
      exact iff_of_false (lift_ope_inr_l I nm keep hnm (hP P hm) e y)
        (lift_ope_inr_l I nm keep hnm (hP Q hm') e y)
    | inl x =>
      cases y with
      | inr e =>
        exact iff_of_false (lift_ope_inr_r I nm keep hnm (hP P hm) _ e)
          (lift_ope_inr_r I nm keep hnm (hP Q hm') _ e)
      | inl y =>
        rw [lift_ope_inl I nm keep hnm P x y, lift_ope_inl I nm keep hnm Q x y]
        exact h j k P Q hj hk x y
  | disjointObjectProperties Ps =>
    have hP := ok_flatMap_op keep hok
    intro j k P Q hjk hj hk x y hxy
    have hm := List.mem_of_getElem? hj
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm (hP P hm) hxy.1
    exact h j k P Q hjk hj hk x' y' ⟨h1, (lift_ope_inl I nm keep hnm Q x' y').1 hxy.2⟩
  | inverseObjectProperties P₁ P₂ =>
    have h' := ok_append keep hok
    have hP₁ := ok_op keep h'.1
    have hP₂ := ok_op keep h'.2
    intro x y
    cases x with
    | inr e =>
      exact iff_of_false (lift_ope_inr_l I nm keep hnm hP₁ e y)
        (lift_ope_inr_r I nm keep hnm hP₂ y e)
    | inl x =>
      cases y with
      | inr e =>
        exact iff_of_false (lift_ope_inr_r I nm keep hnm hP₁ _ e)
          (lift_ope_inr_l I nm keep hnm hP₂ e _)
      | inl y =>
        rw [lift_ope_inl I nm keep hnm P₁ x y, lift_ope_inl I nm keep hnm P₂ y x]
        exact h x y
  | objectPropertyDomain P CE =>
    have h' := ok_append keep hok
    intro x y hxy
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm (ok_op keep h'.1) hxy
    exact (ext_inl I nm keep hnm CE h'.2 x').2 (h x' y' h1)
  | objectPropertyRange P CE =>
    have h' := ok_append keep hok
    intro x y hxy
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm (ok_op keep h'.1) hxy
    exact (ext_inl I nm keep hnm CE h'.2 y').2 (h x' y' h1)
  | functionalObjectProperty P =>
    have hP := ok_op keep hok
    intro x y₁ y₂ h₁ h₂
    obtain ⟨x', y₁', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm hP h₁
    obtain ⟨x'', y₂', hx, rfl, h2⟩ := lift_ope_cases I nm keep hnm hP h₂
    cases hx
    rw [h x' y₁' y₂' h1 h2]
  | inverseFunctionalObjectProperty P =>
    have hP := ok_op keep hok
    intro x₁ x₂ y h₁ h₂
    obtain ⟨x₁', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm hP h₁
    obtain ⟨x₂', y'', rfl, hy, h2⟩ := lift_ope_cases I nm keep hnm hP h₂
    cases hy
    rw [h x₁' x₂' y' h1 h2]
  | reflexiveObjectProperty => exact absurd hrl (by simp [Axiom.isRL])
  | irreflexiveObjectProperty P =>
    have hP := ok_op keep hok
    intro x hx
    obtain ⟨x', y', rfl, hy, h1⟩ := lift_ope_cases I nm keep hnm hP hx
    cases hy
    exact h x' h1
  | symmetricObjectProperty P =>
    have hP := ok_op keep hok
    intro x y hxy
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm hP hxy
    exact (lift_ope_inl I nm keep hnm P y' x').2 (h x' y' h1)
  | asymmetricObjectProperty P =>
    have hP := ok_op keep hok
    intro x y hxy hyx
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm hP hxy
    exact h x' y' h1 ((lift_ope_inl I nm keep hnm P y' x').1 hyx)
  | transitiveObjectProperty P =>
    have hP := ok_op keep hok
    intro x y z hxy hyz
    obtain ⟨x', y', rfl, rfl, h1⟩ := lift_ope_cases I nm keep hnm hP hxy
    obtain ⟨y'', z', hy, rfl, h2⟩ := lift_ope_cases I nm keep hnm hP hyz
    cases hy
    exact (lift_ope_inl I nm keep hnm P x' z').2 (h x' y' z' h1 h2)
  | subDataPropertyOf P₁ P₂ =>
    have hP := ok_dpUses keep (Ps := [P₁, P₂]) hok
    intro x y hxy
    obtain ⟨x', rfl, h1⟩ := lift_dp_cases I nm keep hnm (hP P₁ (by simp)) hxy
    exact h x' y h1
  | equivalentDataProperties Ps =>
    have hP := ok_dpUses keep hok
    intro j k P Q hj hk x y
    cases x with
    | inl x => exact h j k P Q hj hk x y
    | inr e => exact iff_of_false (hP P (List.mem_of_getElem? hj)) (hP Q (List.mem_of_getElem? hk))
  | disjointDataProperties Ps =>
    have hP := ok_dpUses keep hok
    intro j k P Q hjk hj hk x y hxy
    obtain ⟨x', rfl, h1⟩ := lift_dp_cases I nm keep hnm (hP P (List.mem_of_getElem? hj)) hxy.1
    exact h j k P Q hjk hj hk x' y ⟨h1, hxy.2⟩
  | dataPropertyDomain P CE =>
    have hP := ok_dp keep (P := P) (hok _ (List.mem_cons_self ..))
    have hc : ∀ u ∈ CE.uses, Ok keep u := fun u hu => hok u (List.mem_cons_of_mem _ hu)
    intro x y hxy
    obtain ⟨x', rfl, h1⟩ := lift_dp_cases I nm keep hnm hP hxy
    exact (ext_inl I nm keep hnm CE hc x').2 (h x' y h1)
  | dataPropertyRange P DR =>
    have hP := ok_dp keep (P := P) (hok _ (List.mem_cons_self ..))
    intro x y hxy
    obtain ⟨x', rfl, h1⟩ := lift_dp_cases I nm keep hnm hP hxy
    exact (lift_dr I nm keep hnm DR [y]).2 (h x' y h1)
  | functionalDataProperty P =>
    have hP := ok_dp keep (P := P) (hok _ (List.mem_cons_self ..))
    intro x y₁ y₂ h₁ h₂
    obtain ⟨x', rfl, h1⟩ := lift_dp_cases I nm keep hnm hP h₁
    exact h x' y₁ y₂ h1 h₂
  | datatypeDefinition DT DR =>
    intro ys
    rw [lift_dr I nm keep hnm (.datatype DT) ys, lift_dr I nm keep hnm DR ys]
    exact h ys
  | hasKey CE ops dps => exact absurd rfl (hnk CE ops dps)
  | sameIndividual as =>
    have hi := ok_inds I nm keep hnm hok
    intro j k a b hj hk
    rw [hi a (List.mem_of_getElem? hj), hi b (List.mem_of_getElem? hk), h j k a b hj hk]
  | differentIndividuals as =>
    have hi := ok_inds I nm keep hnm hok
    intro j k a b hjk hj hk he
    rw [hi a (List.mem_of_getElem? hj), hi b (List.mem_of_getElem? hk)] at he
    exact h j k a b hjk hj hk (Sum.inl.inj he)
  | classAssertion CE a =>
    have h' := ok_append keep hok
    show CE.ext (L) ((L).ind a)
    rw [lift_ind I nm keep hnm a h'.2]
    exact (ext_inl I nm keep hnm CE h'.1 _).2 h
  | objectPropertyAssertion P a₁ a₂ =>
    have h' := ok_append keep hok
    have h'' := ok_append keep h'.1
    show (L).ope P ((L).ind a₁) ((L).ind a₂)
    rw [lift_ind I nm keep hnm a₁ h''.2, lift_ind I nm keep hnm a₂ h'.2]
    exact (lift_ope_inl I nm keep hnm P _ _).2 h
  | negativeObjectPropertyAssertion P a₁ a₂ =>
    have h' := ok_append keep hok
    have h'' := ok_append keep h'.1
    show ¬ (L).ope P ((L).ind a₁) ((L).ind a₂)
    rw [lift_ind I nm keep hnm a₁ h''.2, lift_ind I nm keep hnm a₂ h'.2]
    exact fun hh => h ((lift_ope_inl I nm keep hnm P _ _).1 hh)
  | dataPropertyAssertion P a lt =>
    have ha : ∀ u ∈ a.uses, Ok keep u := fun u hu => hok u (by
      simp only [Axiom.uses, List.cons_append, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hu))
    show (L).dp P ((L).ind a) ((L).lit lt)
    rw [lift_ind I nm keep hnm a ha]
    exact h
  | negativeDataPropertyAssertion P a lt =>
    have ha : ∀ u ∈ a.uses, Ok keep u := fun u hu => hok u (by
      simp only [Axiom.uses, List.cons_append, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hu))
    show ¬ (L).dp P ((L).ind a) ((L).lit lt)
    rw [lift_ind I nm keep hnm a ha]
    exact h
  | annotationAssertion => trivial
  | subAnnotationPropertyOf => trivial
  | annotationPropertyDomain => trivial
  | annotationPropertyRange => trivial

/-- A PR1 assertion that holds in the lift holds in `I`: an individual that
denotes a fresh element is in owl:Thing only, is related by the top
properties only, and equals no other named individual. -/
theorem unlift_pr1 {ax : Axiom} (hpr : ax.isPR1Assertion = true) (f : NodeID → (L).Obj)
    (g : NodeID → I.Obj) (hs : ((L).reinterp f).sat ax) : (I.reinterp g).sat ax := by
  cases ax with
  | classAssertion CE a =>
    cases CE <;> try (simp [Axiom.isPR1Assertion] at hpr; done)
    rename_i C
    cases a with
    | anon _ => simp [Axiom.isPR1Assertion] at hpr
    | named i =>
      change liftCls I C (liftInd I keep (.named i)) at hs
      show I.cls C (I.ind (.named i))
      by_cases hk : keep i
      · rw [liftInd_named_of I hk] at hs; exact hs
      · rw [liftInd_named_not I hk] at hs
        change C = V.owlThing at hs
        subst hs; exact I.cls_thing _
  | objectPropertyAssertion P a₁ a₂ =>
    cases P with
    | inv _ => simp [Axiom.isPR1Assertion] at hpr
    | op P =>
      cases a₁ with
      | anon _ => simp [Axiom.isPR1Assertion] at hpr
      | named i =>
        cases a₂ with
        | anon _ => simp [Axiom.isPR1Assertion] at hpr
        | named j =>
          change liftOp I P (liftInd I keep (.named i)) (liftInd I keep (.named j)) at hs
          show I.op P (I.ind (.named i)) (I.ind (.named j))
          by_cases hi : keep i
          · by_cases hj : keep j
            · rw [liftInd_named_of I hi, liftInd_named_of I hj] at hs; exact hs
            · rw [liftInd_named_of I hi, liftInd_named_not I hj] at hs
              change P = V.owlTopObjectProperty at hs
              subst hs; exact I.op_top _ _
          · by_cases hj : keep j
            · rw [liftInd_named_not I hi, liftInd_named_of I hj] at hs
              change P = V.owlTopObjectProperty at hs
              subst hs; exact I.op_top _ _
            · rw [liftInd_named_not I hi, liftInd_named_not I hj] at hs
              change P = V.owlTopObjectProperty at hs
              subst hs; exact I.op_top _ _
  | dataPropertyAssertion P a lt =>
    cases a with
    | anon _ => simp [Axiom.isPR1Assertion] at hpr
    | named i =>
      change liftDp I P (liftInd I keep (.named i)) (I.lit lt) at hs
      show I.dp P (I.ind (.named i)) (I.lit lt)
      by_cases hi : keep i
      · rw [liftInd_named_of I hi] at hs; exact hs
      · rw [liftInd_named_not I hi] at hs
        change P = V.owlTopDataProperty at hs
        subst hs; exact I.dp_top _ _
  | sameIndividual as =>
    have hnamed : ∀ a ∈ as, ∃ x, a = .named x := by
      intro a ha
      have := List.all_eq_true.1 (by simpa [Axiom.isPR1Assertion] using hpr) a ha
      cases a with
      | named x => exact ⟨x, rfl⟩
      | anon _ => simp at this
    intro j k a b hj hk
    have hs' := hs j k a b hj hk
    obtain ⟨x, rfl⟩ := hnamed a (List.mem_of_getElem? hj)
    obtain ⟨y, rfl⟩ := hnamed b (List.mem_of_getElem? hk)
    change liftInd I keep (.named x) = liftInd I keep (.named y) at hs'
    show I.ind (.named x) = I.ind (.named y)
    by_cases hxy : x = y
    · rw [hxy]
    by_cases hx : keep x
    · by_cases hy : keep y
      · rw [liftInd_named_of I hx, liftInd_named_of I hy] at hs'; exact Sum.inl.inj hs'
      · rw [liftInd_named_of I hx, liftInd_named_not I hy] at hs'; exact nomatch hs'
    · by_cases hy : keep y
      · rw [liftInd_named_not I hx, liftInd_named_of I hy] at hs'; exact nomatch hs'
      · rw [liftInd_named_not I hx, liftInd_named_not I hy] at hs'
        exact absurd (Sum.inr.inj hs') hxy
  | _ => simp [Axiom.isPR1Assertion] at hpr

end Lift

end Complete
end Full
end OwlRlPr1
