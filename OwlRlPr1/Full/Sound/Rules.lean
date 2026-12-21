import OwlRlPr1.Full.Sound.Basic
import OwlRlPr1.Full.Pinned.Rules

/-!
# Every rule of Tables 4-9 holds in the structure

One theorem per rule (for a schema, per instance). The structure is the one
of `Sound/Model.lean` for any context and any value of the blank nodes, so
the theorems hold for both readings and for both choices of `keep`. Two
rules need side conditions:

* prp-key needs every kept object to be named (`keep_named_all`), which is
  how the repaired theorem builds the structure; the guarded variant
  (`prpKeyNamed_holds`) needs nothing, the guard atoms supply NAMED;
* cls-maxc1, cls-maxc2 and cls-maxqc1 to cls-maxqc4 need the cardinality
  literals 0 and 1 to denote different terms (`DatatypeMap.SeparatesCards`).

The tables are assembled with `Pinned.Rules.Tables` at the end, which gives
the count per table.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound

variable {c : Ctx} {β : BNode → E c}

open Dom Rules

theorem holds_tr (σ : Var → E c) (s p o : Term) :
    (Rules.tr s p o).holds (model c β) σ ↔
      Tm c (s.eval (model c β) σ) (p.eval (model c β) σ) (o.eval (model c β) σ) := Iff.rfl

@[simp] theorem eval_v (σ : Var → E c) (s : String) :
    (Rules.v s).eval (model c β) σ = σ (.v s) := rfl
@[simp] theorem eval_vi (σ : Var → E c) (s : String) (k : Nat) :
    (Rules.vi s k).eval (model c β) σ = σ (.i s k) := rfl
@[simp] theorem eval_c (σ : Var → E c) (i : IRI) :
    (Rules.c i).eval (model c β) σ = valIRI c i := rfl
@[simp] theorem eval_nn (σ : Var → E c) (n : Nat) :
    (Rules.nn n).eval (model c β) σ = litVal c (nnLit n) := rfl
@[simp] theorem eval_lit (σ : Var → E c) (lt : Literal) :
    (Rules.lit lt).eval (model c β) σ = litVal c lt := rfl
@[simp] theorem eval_var (σ : Var → E c) (x : Var) :
    (Term.var x).eval (model c β) σ = σ x := rfl

attribute [local simp] holds_tr Rules.sameAs Rules.owl Rules.rdfType Rules.sco Rules.spo
  Rules.eqc Rules.eqp Rules.dom Rules.rng Rules.onProperty Rules.rdfFirst Rules.rdfRest Rules.rdfNil
  Head.holds Tm_ent V.owlThing V.owlNothing

/-! ## Lists -/

/-- `LIST[h, e1, ..., en]` holds exactly of the list of the values. -/
theorem listGo_val (σ : Var → E c) (tag : String) :
    ∀ (es : List Term) (h : Term) (k : Nat), es ≠ [] →
      (∀ a ∈ Rules.listGo tag h k es, a.holds (model c β) σ) →
      h.eval (model c β) σ = .lst (es.map (·.eval (model c β) σ))
  | [], _, _, hne, _ => absurd rfl hne
  | [e], h, k, _, hb => by
    have h1 := hb (tr h rdfFirst e) (by simp [Rules.listGo])
    have h2 := hb (tr h rdfRest rdfNil) (by simp [Rules.listGo])
    simp at h1 h2
    obtain ⟨l, hl⟩ := h1
    obtain ⟨e', l', hl', hn⟩ := h2
    have := listVal_eq_nil hn.symm
    subst this
    rw [hl] at hl'
    simp only [Dom.lst.injEq, List.cons.injEq] at hl'
    rw [hl, hl'.2]; rfl
  | e1 :: e2 :: es, h, k, _, hb => by
    have h1 := hb (tr h rdfFirst e1) (by simp [Rules.listGo])
    have h2 := hb (tr h rdfRest (.var (.cell tag k))) (by simp [Rules.listGo])
    have ih := listGo_val σ tag (e2 :: es) (.var (.cell tag k)) (k + 1) (by simp)
      (fun a ha => hb a (by simp only [Rules.listGo, List.mem_cons]; exact Or.inr (Or.inr ha)))
    simp at h1 h2 ih
    obtain ⟨l, hl⟩ := h1
    obtain ⟨e', l', hl', hn⟩ := h2
    rw [ih] at hn
    obtain ⟨hl'', -⟩ := listVal_ne_nil_lst hn.symm
    rw [hl] at hl'
    simp only [Dom.lst.injEq, List.cons.injEq] at hl'
    rw [hl, hl'.2, hl'']
    simp

theorem LIST_val (σ : Var → E c) {r : Rule} (hb : ∀ a ∈ r.body, a.holds (model c β) σ)
    {tag : String} {h : Term} {es : List Term} (hne : es ≠ [])
    (hsub : ∀ a ∈ Rules.LIST tag h es, a ∈ r.body) :
    h.eval (model c β) σ = .lst (es.map (·.eval (model c β) σ)) :=
  listGo_val σ tag es h 2 hne (fun a ha => hb a (hsub a ha))

theorem idx_ne_nil {s : String} {n : Nat} (hn : 1 ≤ n) : Rules.idx s n ≠ [] := by
  simp [Rules.idx]; omega

theorem idx_eval (σ : Var → E c) (s : String) (n : Nat) :
    (Rules.idx s n).map (·.eval (model c β) σ) = (List.range n).map fun k => σ (.i s (k + 1)) := by
  simp [Rules.idx, List.map_map, Function.comp_def]

theorem mem_idx_eval {σ : Var → E c} {s : String} {n : Nat} {e : E c}
    (h : e ∈ (List.range n).map fun k => σ (.i s (k + 1))) : ∃ k, k < n ∧ e = σ (.i s (k + 1)) := by
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl⟩

theorem getElem?_idx_eval (σ : Var → E c) (s : String) {n k : Nat} (hk : k < n) :
    ((List.range n).map fun k => σ (.i s (k + 1)))[k]? = some (σ (.i s (k + 1))) := by
  simp [hk]

/-! ## Classes and restrictions -/

theorem indName_cext1 {i : IRI} (h : indName c i = true) (x : E c) : ¬ cext1Ent c i x := by
  simp only [indName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨hr, hu⟩ := h
  have hk : ∀ k, (i, k) ∈ c.O.uses → k = Kind.individual := fun k hk => by
    rcases hu _ hk with h | h
    · exact absurd rfl h
    · exact h
  cases x with
  | obj o =>
    rintro ⟨h1 | h1, -⟩
    · subst h1; simp [V.owlThing, IRI.isReserved] at hr
    · cases hk _ h1.2
  | dat d =>
    rintro ⟨-, -, h1 | h1, -⟩
    · rw [hr] at h1; cases h1
    · cases hk _ h1
  | _ => exact id

/-- A class term that is not a reserved class of `mk` reads as its extension. -/
theorem typ_valCE {CE : ClassExpr} (h : nonMetaCE CE) (x : E c) : typ c x (valCE c CE) ↔ cx c CE x := by
  cases CE with
  | cls C =>
    simp only [nonMetaCE] at h
    simp only [valCE, cx]
    rcases valIRI_cases (c := c) C with hv | ⟨hi, hv⟩ <;> rw [hv]
    · exact typ_none h x
    · exact ⟨fun h' => absurd h' id, fun h' => absurd h' (indName_cext1 hi x)⟩
  | _ => rfl

theorem rl_dt_reserved : ∀ DT ∈ rlDatatypes, DT.isReserved = true ∧ mk DT = .none ∧
    DT ≠ V.owlThing ∧ DT ≠ V.owlNothing := by decide

theorem typ_valDR {DR : DataRange} (h : DR.isRL = true) (x : E c) : typ c x (valDR c DR) ↔ dx c DR x := by
  cases DR with
  | datatype DT =>
    simp only [DataRange.isRL, List.contains_iff_mem] at h
    obtain ⟨hr, hm, -⟩ := rl_dt_reserved DT h
    simp only [valDR, dx, valIRI_res hr]
    exact typ_none hm x
  | intersectionOf => rfl
  | _ => simp [DataRange.isRL] at h

theorem rProp_isProp {R : ClassExpr} {p : E c} (hw : WK c R) (h : rProp c R = some p) :
    isProp c p := by
  cases R with
  | objectSomeValuesFrom P CE | objectAllValuesFrom P CE =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inl hw.1
  | objectHasValue P a =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inl hw
  | objectMaxCardinality n P =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inl hw.1
  | objectMaxCardinalityQ n P CE =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inl hw.1
  | dataSomeValuesFrom Ps DR | dataAllValuesFrom Ps DR =>
    match Ps, hw, h with
    | [P], hw, h => simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inr hw.1
  | dataHasValue P lt =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inr hw
  | dataMaxCardinality n P =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inr hw.1
  | dataMaxCardinalityQ n P DR =>
    simp only [rProp, Option.some.injEq] at h; subst h; exact Or.inr hw.1
  | _ => simp [WK] at hw

/-- The extension of a well-kinded existential restriction. -/
theorem svf_cx {R : ClassExpr} {y p : E c} (hw : WK c R) (hs : rSvf c R = some y)
    (hp : rProp c R = some p) (x : E c) : cx c R x ↔ ∃ v, pext c p x v ∧ typ c v y := by
  cases R with
  | objectSomeValuesFrom P CE =>
    simp only [rSvf, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp
    simp only [cx, typ_valCE hw.2]
  | dataSomeValuesFrom Ps DR =>
    match Ps, hw, hs, hp with
    | [P], hw, hs, hp =>
      simp only [rSvf, Option.some.injEq] at hs
      simp only [rProp, Option.some.injEq] at hp
      subst hs hp
      simp only [cx, typ_valDR hw.2]
  | _ => simp [rSvf] at hs

theorem avf_cx {R : ClassExpr} {y p : E c} (hw : WK c R) (hs : rAvf c R = some y)
    (hp : rProp c R = some p) (x : E c) : cx c R x ↔ isObj c x ∧ ∀ v, pext c p x v → typ c v y := by
  cases R with
  | objectAllValuesFrom P CE =>
    simp only [rAvf, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp
    simp only [cx, typ_valCE hw.2]
  | dataAllValuesFrom Ps DR =>
    match Ps, hw, hs, hp with
    | [P], hw, hs, hp =>
      simp only [rAvf, Option.some.injEq] at hs
      simp only [rProp, Option.some.injEq] at hp
      subst hs hp
      simp only [cx, typ_valDR hw.2]
  | _ => simp [rAvf] at hs

theorem hv_cx {R : ClassExpr} {y p : E c} (hs : rHv c R = some y)
    (hp : rProp c R = some p) (x : E c) : cx c R x ↔ pext c p x y := by
  cases R with
  | objectHasValue P a =>
    simp only [rHv, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp; rfl
  | dataHasValue P lt =>
    simp only [rHv, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp; rfl
  | _ => simp [rHv] at hs

theorem maxc_cx {R : ClassExpr} {n' p : E c} (hw : WK c R) (hs : rMaxc c R = some n')
    (hp : rProp c R = some p) : ∃ n, n ≤ 1 ∧ n' = litVal c (nnLit n) ∧
      ∀ x, cx c R x ↔ isObj c x ∧ maxSem c n (pext c p x) := by
  cases R with
  | objectMaxCardinality n P =>
    simp only [rMaxc, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp
    exact ⟨n, hw.2, rfl, fun x => Iff.rfl⟩
  | dataMaxCardinality n P =>
    simp only [rMaxc, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    subst hs hp
    exact ⟨n, hw.2, rfl, fun x => Iff.rfl⟩
  | _ => simp [rMaxc] at hs

theorem maxqc_cx {R : ClassExpr} {n' p cl : E c} (hw : WK c R) (hs : rMaxqc c R = some n')
    (hp : rProp c R = some p) (hc : rOnClass c R = some cl) : ∃ n, n ≤ 1 ∧ n' = litVal c (nnLit n) ∧
      isObjProp c p ∧ ∀ x, cx c R x ↔ isObj c x ∧ maxSem c n (fun y => pext c p x y ∧ typ c y cl) := by
  cases R with
  | objectMaxCardinalityQ n P CE =>
    simp only [rMaxqc, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    simp only [rOnClass, Option.some.injEq] at hc
    subst hs hp hc
    refine ⟨n, hw.2.1, rfl, hw.1, fun x => ?_⟩
    simp only [cx, typ_valCE hw.2.2]
  | _ => simp [rOnClass] at hc

theorem maxdqc_cx {R : ClassExpr} {n' p d : E c} (hw : WK c R) (hs : rMaxqc c R = some n')
    (hp : rProp c R = some p) (hc : rOnDR c R = some d) : ∃ n, n ≤ 1 ∧ n' = litVal c (nnLit n) ∧
      ∀ x, cx c R x ↔ isObj c x ∧ maxSem c n (fun y => pext c p x y ∧ typ c y d) := by
  cases R with
  | dataMaxCardinalityQ n P DR =>
    simp only [rMaxqc, Option.some.injEq] at hs
    simp only [rProp, Option.some.injEq] at hp
    simp only [rOnDR, Option.some.injEq] at hc
    subst hs hp hc
    refine ⟨n, hw.2.1, rfl, fun x => ?_⟩
    simp only [cx, typ_valDR hw.2.2]
  | _ => simp [rOnDR] at hc

/-- An existential restriction on owl:Thing is on an object property. -/
theorem svf_thing_obj {R : ClassExpr} {p : E c} (hw : WK c R) (hs : rSvf c R = some (.ent V.owlThing))
    (hp : rProp c R = some p) : isObjProp c p := by
  cases R with
  | objectSomeValuesFrom P CE =>
    simp only [rProp, Option.some.injEq] at hp
    subst hp; exact hw.1
  | dataSomeValuesFrom Ps DR =>
    match Ps, hw, hs, hp with
    | [P], hw, hs, hp =>
      exfalso
      simp only [rSvf, Option.some.injEq] at hs
      cases DR with
      | datatype DT =>
        simp only [valDR] at hs
        have := valIRI_ent hs
        subst this
        simp [WK, DataRange.isRL, rlDatatypes, V.owlThing] at hw
      | _ => simp [valDR] at hs
  | _ => simp [rSvf] at hs

/-- The `owl:Thing` filler of a qualified restriction. -/
theorem valCE_thing {CE : ClassExpr} (h : valCE c CE = .ent V.owlThing) : CE = .cls V.owlThing := by
  cases CE with
  | cls C => simp only [valCE] at h; rw [valIRI_ent h]
  | _ => simp [valCE] at h

/-- The value of the body atoms of a rule. -/
theorem body_atom {r : Rule} {σ : Var → E c} (hb : ∀ a ∈ r.body, a.holds (model c β) σ)
    {s p o : Term} (h : Rules.tr s p o ∈ r.body) :
    Tm c (s.eval (model c β) σ) (p.eval (model c β) σ) (o.eval (model c β) σ) := hb _ h

theorem keyAtoms_mem {s : Term} {n k : Nat} (hk : k < n) :
    Rules.tr s (vi "p" (k + 1)) (vi "z" (k + 1)) ∈ Rules.keyAtoms s n := by
  simp only [Rules.keyAtoms, List.mem_map, List.mem_range]
  exact ⟨k, hk, rfl⟩

theorem chainRel_of (f g : Nat → E c) :
    ∀ m a, (∀ k < m, pext c (f (a + k)) (g (a + k)) (g (a + k + 1))) →
      chainRel c ((List.range' a m).map f) (g a) (g (a + m))
  | 0, a, _ => by simp [chainRel]
  | m + 1, a, h => by
    simp only [List.range'_succ, List.map_cons, chainRel]
    refine ⟨g (a + 1), by simpa using h 0 (by omega), ?_⟩
    have := chainRel_of f g m (a + 1) (fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at this)
    rwa [show a + 1 + m = a + (m + 1) by omega] at this

/-! ## Table 4 -/

theorem eqRef_holds : eqRef.Holds (model c β) := by
  intro σ _ a ha
  simp only [eqRef, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp

theorem eqSym_holds : eqSym.Holds (model c β) := by
  intro σ hb a ha
  simp only [eqSym, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqSym])
  simp at h ⊢; exact h.symm

theorem eqTrans_holds : eqTrans.Holds (model c β) := by
  intro σ hb a ha
  simp only [eqTrans, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqTrans])
  have h2 := hb (tr (v "y") Rules.sameAs (v "z")) (by simp [eqTrans])
  simp at h1 h2 ⊢; exact h1.trans h2

theorem eqRepS_holds : eqRepS.Holds (model c β) := by
  intro σ hb a ha
  simp only [eqRepS, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "s") Rules.sameAs (v "s'")) (by simp [eqRepS])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepS])
  simp only [holds_tr, eval_v, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same] at h1
  simp only [holds_tr, eval_v] at h2 ⊢; rw [← h1]; exact h2

theorem eqRepP_holds : eqRepP.Holds (model c β) := by
  intro σ hb a ha
  simp only [eqRepP, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.sameAs (v "p'")) (by simp [eqRepP])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepP])
  simp only [holds_tr, eval_v, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same] at h1
  simp only [holds_tr, eval_v] at h2 ⊢; rw [← h1]; exact h2

theorem eqRepO_holds : eqRepO.Holds (model c β) := by
  intro σ hb a ha
  simp only [eqRepO, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "o") Rules.sameAs (v "o'")) (by simp [eqRepO])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepO])
  simp only [holds_tr, eval_v, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same] at h1
  simp only [holds_tr, eval_v] at h2 ⊢; rw [← h1]; exact h2

theorem eqDiff1_holds : eqDiff1.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqDiff1])
  have h2 := hb (tr (v "x") (Rules.owl "differentFrom") (v "y")) (by simp [eqDiff1])
  simp at h1 h2; exact h2 h1

/-! ## Table 5 (first rules) -/

theorem prpDom_holds : prpDom.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpDom, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.dom (v "c")) (by simp [prpDom])
  have h2 := hb (tr (v "x") (v "p") (v "y")) (by simp [prpDom])
  simp only [holds_tr, eval_v] at h2
  simp at h1 ⊢
  exact h1.2 _ _ ((Tm_prop h1.1 _ _).1 h2)

theorem eqDiff2_holds (n i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (eqDiff2 n i j).Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.rdfType (Rules.owl "AllDifferent")) (by simp [eqDiff2])
  have h2 := hb (tr (v "x") (Rules.owl "members") (v "y")) (by simp [eqDiff2])
  have h3 := hb (tr (vi "z" i) Rules.sameAs (vi "z" j)) (by simp [eqDiff2])
  have hL := LIST_val σ hb (tag := "L") (h := v "y") (es := idx "z" n) (idx_ne_nil (by omega))
    (fun a ha => by simp only [eqDiff2, List.mem_append]; exact Or.inl (Or.inr ha))
  rw [idx_eval] at hL
  simp [typ, metaSem] at h1 h2 h3 hL
  obtain ⟨l, hx, hd⟩ := h1
  obtain ⟨l', hx', hy⟩ := h2
  rw [hx] at hx'; cases hx'
  rw [hL] at hy
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hy.symm
  apply hd (i - 1) (j - 1) _ _ (by omega) (getElem?_idx_eval σ "z" (by omega))
    (getElem?_idx_eval σ "z" (by omega))
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact h3

theorem eqDiff3_holds (n i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (eqDiff3 n i j).Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.rdfType (Rules.owl "AllDifferent")) (by simp [eqDiff3])
  have h2 := hb (tr (v "x") (Rules.owl "distinctMembers") (v "y")) (by simp [eqDiff3])
  have h3 := hb (tr (vi "z" i) Rules.sameAs (vi "z" j)) (by simp [eqDiff3])
  have hL := LIST_val σ hb (tag := "L") (h := v "y") (es := idx "z" n) (idx_ne_nil (by omega))
    (fun a ha => by simp only [eqDiff3, List.mem_append]; exact Or.inl (Or.inr ha))
  rw [idx_eval] at hL
  simp [typ, metaSem] at h1 h2 h3 hL
  obtain ⟨l, hx, hd⟩ := h1
  obtain ⟨l', hx', hy⟩ := h2
  rw [hx] at hx'; cases hx'
  rw [hL] at hy
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hy.symm
  apply hd (i - 1) (j - 1) _ _ (by omega) (getElem?_idx_eval σ "z" (by omega))
    (getElem?_idx_eval σ "z" (by omega))
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact h3

/-! ## Table 5 -/

theorem prpAp_holds (ap : IRI) : (prpAp ap).Holds (model c β) := by
  intro σ _ a ha
  simp only [prpAp, List.mem_singleton] at ha; subst ha
  simp [typ, metaSem]

theorem prpRng_holds : prpRng.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpRng, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rng (v "c")) (by simp [prpRng])
  have h2 := hb (tr (v "x") (v "p") (v "y")) (by simp [prpRng])
  simp only [holds_tr, eval_v] at h2
  simp at h1 ⊢
  exact h1.2 _ _ ((Tm_prop h1.1 _ _).1 h2)

theorem prpFp_holds : prpFp.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpFp, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "FunctionalProperty")) (by simp [prpFp])
  have h2 := hb (tr (v "x") (v "p") (vi "y" 1)) (by simp [prpFp])
  have h3 := hb (tr (v "x") (v "p") (vi "y" 2)) (by simp [prpFp])
  simp only [holds_tr, eval_v, eval_vi] at h2 h3
  simp [typ, metaSem] at h1 ⊢
  exact h1.2 _ _ _ ((Tm_prop h1.1 _ _).1 h2) ((Tm_prop h1.1 _ _).1 h3)

theorem prpIfp_holds : prpIfp.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpIfp, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "InverseFunctionalProperty")) (by simp [prpIfp])
  have h2 := hb (tr (vi "x" 1) (v "p") (v "y")) (by simp [prpIfp])
  have h3 := hb (tr (vi "x" 2) (v "p") (v "y")) (by simp [prpIfp])
  simp only [holds_tr, eval_v, eval_vi] at h2 h3
  simp [typ, metaSem] at h1 ⊢
  exact h1.2 _ _ _ ((Tm_prop h1.1 _ _).1 h2) ((Tm_prop h1.1 _ _).1 h3)

theorem prpIrp_holds : prpIrp.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "IrreflexiveProperty")) (by simp [prpIrp])
  have h2 := hb (tr (v "x") (v "p") (v "x")) (by simp [prpIrp])
  simp only [holds_tr, eval_v] at h2
  simp [typ, metaSem] at h1
  exact h1.2 _ ((Tm_prop h1.1 _ _).1 h2)

theorem prpSymp_holds : prpSymp.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpSymp, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "SymmetricProperty")) (by simp [prpSymp])
  have h2 := hb (tr (v "x") (v "p") (v "y")) (by simp [prpSymp])
  simp only [holds_tr, eval_v] at h2 ⊢
  simp [typ, metaSem] at h1
  exact (Tm_prop h1.1 _ _).2 (h1.2 _ _ ((Tm_prop h1.1 _ _).1 h2))

theorem prpAsyp_holds : prpAsyp.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "AsymmetricProperty")) (by simp [prpAsyp])
  have h2 := hb (tr (v "x") (v "p") (v "y")) (by simp [prpAsyp])
  have h3 := hb (tr (v "y") (v "p") (v "x")) (by simp [prpAsyp])
  simp only [holds_tr, eval_v] at h2 h3
  simp [typ, metaSem] at h1
  exact h1.2 _ _ ((Tm_prop h1.1 _ _).1 h2) ((Tm_prop h1.1 _ _).1 h3)

theorem prpTrp_holds : prpTrp.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpTrp, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rdfType (Rules.owl "TransitiveProperty")) (by simp [prpTrp])
  have h2 := hb (tr (v "x") (v "p") (v "y")) (by simp [prpTrp])
  have h3 := hb (tr (v "y") (v "p") (v "z")) (by simp [prpTrp])
  simp only [holds_tr, eval_v] at h2 h3 ⊢
  simp [typ, metaSem] at h1
  exact (Tm_prop h1.1 _ _).2 (h1.2 _ _ _ ((Tm_prop h1.1 _ _).1 h2) ((Tm_prop h1.1 _ _).1 h3))

theorem prpSpo1_holds : prpSpo1.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpSpo1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [prpSpo1])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpSpo1])
  simp only [holds_tr, eval_v, eval_vi] at h2 ⊢
  simp at h1
  exact (Tm_prop h1.2.1 _ _).2 (h1.2.2 _ _ ((Tm_prop h1.1 _ _).1 h2))

theorem prpSpo2_holds (n : Nat) (hn : 1 ≤ n) : (prpSpo2 n).Holds (model c β) := by
  intro σ hb a ha
  simp only [prpSpo2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") (Rules.owl "propertyChainAxiom") (v "x")) (by simp [prpSpo2])
  have hL := LIST_val σ hb (tag := "L") (h := v "x") (es := idx "p" n) (idx_ne_nil hn)
    (fun a ha => by simp only [prpSpo2, List.mem_append]; exact Or.inl (Or.inr ha))
  rw [idx_eval] at hL
  have hc : ∀ k < n, Tm c (σ (.i "u" (k + 1))) (σ (.i "p" (k + 1))) (σ (.i "u" (k + 2))) :=
    fun k hk => hb (tr (vi "u" (k + 1)) (vi "p" (k + 1)) (vi "u" (k + 2))) (by
      simp only [prpSpo2, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨k, hk, rfl⟩)
  simp at h1 hL
  obtain ⟨hp, l, hx, hl, hch⟩ := h1
  rw [hL] at hx
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hx.symm
  simp only [holds_tr, eval_v, eval_vi]
  rw [Tm_prop hp]
  apply hch
  have hmap : (List.range n).map (fun k => σ (.i "p" (k + 1))) =
      (List.range' 1 n).map (fun k => σ (.i "p" k)) := by
    rw [List.range'_eq_map_range, List.map_map]
    congr 1; funext k; simp [Function.comp_def, Nat.add_comm]
  rw [hmap]
  have := chainRel_of (fun k => σ (.i "p" k)) (fun k => σ (.i "u" k)) n 1 (fun k hk => by
    have h := hc k hk
    have hpk : isProp c (σ (.i "p" (k + 1))) :=
      hl _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    rw [Tm_prop hpk] at h
    show pext c (σ (.i "p" (1 + k))) (σ (.i "u" (1 + k))) (σ (.i "u" (1 + k + 1)))
    rw [show 1 + k = k + 1 by omega, show k + 1 + 1 = k + 2 by omega]; exact h)
  rw [show 1 + n = n + 1 by omega] at this
  exact this

theorem prpEqp1_holds : prpEqp1.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpEqp1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [prpEqp1])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpEqp1])
  simp only [holds_tr, eval_v, eval_vi] at h2 ⊢
  simp at h1
  exact (Tm_prop h1.2.1 _ _).2 ((h1.2.2 _ _).1 ((Tm_prop h1.1 _ _).1 h2))

theorem prpEqp2_holds : prpEqp2.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpEqp2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [prpEqp2])
  have h2 := hb (tr (v "x") (vi "p" 2) (v "y")) (by simp [prpEqp2])
  simp only [holds_tr, eval_v, eval_vi] at h2 ⊢
  simp at h1
  exact (Tm_prop h1.1 _ _).2 ((h1.2.2 _ _).2 ((Tm_prop h1.2.1 _ _).1 h2))

theorem prpPdw_holds : prpPdw.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (vi "p" 1) (Rules.owl "propertyDisjointWith") (vi "p" 2)) (by simp [prpPdw])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpPdw])
  have h3 := hb (tr (v "x") (vi "p" 2) (v "y")) (by simp [prpPdw])
  simp only [holds_tr, eval_v, eval_vi] at h2 h3
  simp at h1
  exact h1.2.2 _ _ ((Tm_prop h1.1 _ _).1 h2) ((Tm_prop h1.2.1 _ _).1 h3)

theorem prpAdp_holds (n i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (prpAdp n i j).Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.rdfType (Rules.owl "AllDisjointProperties")) (by simp [prpAdp])
  have h2 := hb (tr (v "x") (Rules.owl "members") (v "y")) (by simp [prpAdp])
  have h3 := hb (tr (v "u") (vi "p" i) (v "v")) (by simp [prpAdp])
  have h4 := hb (tr (v "u") (vi "p" j) (v "v")) (by simp [prpAdp])
  have hL := LIST_val σ hb (tag := "L") (h := v "y") (es := idx "p" n) (idx_ne_nil (by omega))
    (fun a ha => by simp only [prpAdp, List.mem_append]; exact Or.inl (Or.inr ha))
  rw [idx_eval] at hL
  simp only [holds_tr, eval_v, eval_vi] at h3 h4
  simp [typ, metaSem] at h1 h2 hL
  obtain ⟨l, hx, hp, hd⟩ := h1
  obtain ⟨l', hx', hy⟩ := h2
  rw [hx] at hx'; cases hx'
  rw [hL] at hy
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hy.symm
  have hgi := getElem?_idx_eval σ "p" (show i - 1 < n by omega)
  have hgj := getElem?_idx_eval σ "p" (show j - 1 < n by omega)
  rw [Nat.sub_add_cancel hi] at hgi
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hgj
  have hpi := hp _ (List.mem_of_getElem? hgi)
  have hpj := hp _ (List.mem_of_getElem? hgj)
  exact hd (i - 1) (j - 1) _ _ (by omega) hgi hgj _ _ ((Tm_prop hpi _ _).1 h3)
    ((Tm_prop hpj _ _).1 h4)

theorem prpInv1_holds : prpInv1.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpInv1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) (Rules.owl "inverseOf") (vi "p" 2)) (by simp [prpInv1])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpInv1])
  simp only [holds_tr, eval_v, eval_vi] at h2 ⊢
  simp at h1
  exact (Tm_prop h1.2.1 _ _).2 ((h1.2.2 _ _).1 ((Tm_prop h1.1 _ _).1 h2))

theorem prpInv2_holds : prpInv2.Holds (model c β) := by
  intro σ hb a ha
  simp only [prpInv2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) (Rules.owl "inverseOf") (vi "p" 2)) (by simp [prpInv2])
  have h2 := hb (tr (v "x") (vi "p" 2) (v "y")) (by simp [prpInv2])
  simp only [holds_tr, eval_v, eval_vi] at h2 ⊢
  simp at h1
  exact (Tm_prop h1.1 _ _).2 ((h1.2.2 _ _).2 ((Tm_prop h1.2.1 _ _).1 h2))

/-- The key semantics, applied to the atoms of prp-key. -/
theorem key_apply {σ : Var → E c} {n : Nat} (hn : 1 ≤ n) (hbody : ∀ a ∈ (prpKey n).body, a.holds (model c β) σ)
    (hz : ∀ k < n, isObjProp c (σ (.i "p" (k + 1))) → namedE c (σ (.i "z" (k + 1))))
    (hx : namedE c (σ (.v "x"))) (hy : namedE c (σ (.v "y"))) : σ (.v "x") = σ (.v "y") := by
  have h1 := hbody (tr (v "c") (Rules.owl "hasKey") (v "u")) (by simp [prpKey])
  have hL := LIST_val σ hbody (tag := "L") (h := v "u") (es := idx "p" n) (idx_ne_nil hn)
    (fun a ha => by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inl (Or.inl (Or.inr ha)))
  rw [idx_eval] at hL
  have htx := hbody (tr (v "x") Rules.rdfType (v "c")) (by simp [prpKey])
  have hty := hbody (tr (v "y") Rules.rdfType (v "c")) (by simp [prpKey])
  have hkx : ∀ k < n, Tm c (σ (.v "x")) (σ (.i "p" (k + 1))) (σ (.i "z" (k + 1))) := fun k hk =>
    hbody (tr (v "x") (vi "p" (k + 1)) (vi "z" (k + 1))) (by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inl (Or.inr (Or.inr (keyAtoms_mem hk))))
  have hky : ∀ k < n, Tm c (σ (.v "y")) (σ (.i "p" (k + 1))) (σ (.i "z" (k + 1))) := fun k hk =>
    hbody (tr (v "y") (vi "p" (k + 1)) (vi "z" (k + 1))) (by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr (keyAtoms_mem hk)))
  simp at h1 hL htx hty
  obtain ⟨l, hu, hp, hk⟩ := h1
  rw [hL] at hu
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hu.symm
  apply hk _ _ hx hy htx hty
  intro e he
  obtain ⟨k, hk', rfl⟩ := mem_idx_eval he
  have hpk := hp _ he
  exact ⟨σ (.i "z" (k + 1)), (Tm_prop hpk _ _).1 (hkx k hk'), (Tm_prop hpk _ _).1 (hky k hk'),
    hz k hk'⟩

/-- prp-key holds once every kept object is named, as in the repaired theorem. -/
theorem prpKey_holds (hkn : ∀ o, c.keep o → c.J.named o) (n : Nat) (hn : 1 ≤ n) :
    (prpKey n).Holds (model c β) := by
  intro σ hb a ha
  simp only [prpKey, List.mem_singleton] at ha; subst ha
  have named_of : ∀ e : E c, isObj c e → namedE c e := fun e he => by
    cases e with
    | obj o => exact hkn o.1 o.2
    | _ => exact absurd he id
  have hkx : ∀ k < n, Tm c (σ (.v "x")) (σ (.i "p" (k + 1))) (σ (.i "z" (k + 1))) := fun k hk =>
    hb (tr (v "x") (vi "p" (k + 1)) (vi "z" (k + 1))) (by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inl (Or.inr (Or.inr (keyAtoms_mem hk))))
  have hky : ∀ k < n, Tm c (σ (.v "y")) (σ (.i "p" (k + 1))) (σ (.i "z" (k + 1))) := fun k hk =>
    hb (tr (v "y") (vi "p" (k + 1)) (vi "z" (k + 1))) (by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr (keyAtoms_mem hk)))
  have h1 := hb (tr (v "c") (Rules.owl "hasKey") (v "u")) (by simp [prpKey])
  have hL := LIST_val σ hb (tag := "L") (h := v "u") (es := idx "p" n) (idx_ne_nil hn)
    (fun a ha => by simp only [prpKey, List.mem_append, List.mem_cons]; exact Or.inl (Or.inl (Or.inr ha)))
  rw [idx_eval] at hL
  simp at h1 hL
  obtain ⟨l, hu, hp, -⟩ := h1
  rw [hL] at hu
  obtain ⟨rfl, -⟩ := listVal_ne_nil_lst hu.symm
  have hp0 : isProp c (σ (.i "p" 1)) := hp _ (List.mem_map.2 ⟨0, List.mem_range.2 hn, rfl⟩)
  simp only [holds_tr, eval_v, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same]
  refine key_apply hn hb (fun k hk ho => named_of _ ?_)
    (named_of _ (pext_subj hp0 ((Tm_prop hp0 _ _).1 (hkx 0 hn))))
    (named_of _ (pext_subj hp0 ((Tm_prop hp0 _ _).1 (hky 0 hn))))
  obtain ⟨-, y, -, hy⟩ := pext_obj ho ((Tm_prop (Or.inl ho) _ _).1 (hkx k hk))
  rw [hy]; trivial

/-- The guarded prp-key holds whatever objects are kept. -/
theorem prpKeyNamed_holds (mask : List Bool) (hm : mask ≠ []) :
    (Rules.prpKeyNamed mask).Holds (model c β) := by
  intro σ hb a ha
  simp only [Rules.prpKeyNamed, prpKey, List.mem_singleton] at ha; subst ha
  have hn : 1 ≤ mask.length := by cases mask with | nil => exact absurd rfl hm | cons => simp
  have hbody : ∀ a ∈ (prpKey mask.length).body, a.holds (model c β) σ :=
    fun a ha => hb a (by simp only [Rules.prpKeyNamed, List.mem_append]; exact Or.inl (Or.inl ha))
  have hnx := hb (tr (v "x") Rules.rdfType (Rules.owl "NamedIndividual"))
    (by simp [Rules.prpKeyNamed])
  have hny := hb (tr (v "y") Rules.rdfType (Rules.owl "NamedIndividual"))
    (by simp [Rules.prpKeyNamed])
  simp [typ, metaSem] at hnx hny
  simp only [holds_tr, eval_v, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same]
  refine key_apply hn hbody (fun k hk ho => ?_) hnx hny
  have hg : (if mask.getD k true then tr (vi "z" (k + 1)) Rules.rdfType (Rules.owl "NamedIndividual")
      else tr (vi "p" (k + 1)) Rules.rdfType (Rules.owl "DatatypeProperty")) ∈
      (Rules.prpKeyNamed mask).body := by
    simp only [Rules.prpKeyNamed, List.mem_append]
    exact Or.inr (by simp only [Rules.keyGuards, List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩)
  split at hg
  · have := hb _ hg; simpa [typ, metaSem] using this
  · have := hb _ hg; simp [typ, metaSem] at this; exact absurd this (isObjProp_not_data ho)

theorem prpNpa1_holds : prpNpa1.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "sourceIndividual") (vi "i" 1)) (by simp [prpNpa1])
  have h2 := hb (tr (v "x") (Rules.owl "assertionProperty") (v "p")) (by simp [prpNpa1])
  have h3 := hb (tr (v "x") (Rules.owl "targetIndividual") (vi "i" 2)) (by simp [prpNpa1])
  have h4 := hb (tr (vi "i" 1) (v "p") (vi "i" 2)) (by simp [prpNpa1])
  simp only [holds_tr, eval_v, eval_vi] at h4
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_src, pk_aprop,
    pk_tgtI, pk_tgtV] at h1 h2 h3
  obtain ⟨a1, q1, b1, hx1, e1⟩ := h1
  obtain ⟨a2, q2, b2, hx2, e2, hq, hn⟩ := h2
  obtain ⟨a3, q3, b3, hx3, e3⟩ := h3
  rw [hx1] at hx2 hx3
  simp only [Dom.npa.injEq] at hx2 hx3
  obtain ⟨rfl, rfl, rfl⟩ := hx2
  obtain ⟨-, -, rfl⟩ := hx3
  rw [e1, e2, e3] at h4
  exact hn ((Tm_prop hq _ _).1 h4)

theorem prpNpa2_holds : prpNpa2.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "sourceIndividual") (v "i")) (by simp [prpNpa2])
  have h2 := hb (tr (v "x") (Rules.owl "assertionProperty") (v "p")) (by simp [prpNpa2])
  have h3 := hb (tr (v "x") (Rules.owl "targetValue") (v "lt")) (by simp [prpNpa2])
  have h4 := hb (tr (v "i") (v "p") (v "lt")) (by simp [prpNpa2])
  simp only [holds_tr, eval_v, eval_vi] at h4
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_src, pk_aprop,
    pk_tgtI, pk_tgtV] at h1 h2 h3
  obtain ⟨a1, q1, b1, hx1, e1⟩ := h1
  obtain ⟨a2, q2, b2, hx2, e2, hq, hn⟩ := h2
  obtain ⟨a3, q3, b3, hx3, e3⟩ := h3
  rw [hx1] at hx2 hx3
  simp only [Dom.npa.injEq] at hx2 hx3
  obtain ⟨rfl, rfl, rfl⟩ := hx2
  obtain ⟨-, -, rfl⟩ := hx3
  rw [e1, e2, e3] at h4
  exact hn ((Tm_prop hq _ _).1 h4)

/-! ## Table 6 -/

theorem clsThing_holds : clsThing.Holds (model c β) := by
  intro σ _ a ha
  simp only [clsThing, List.mem_singleton] at ha; subst ha
  simp only [holds_tr, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf, Tm_ent, pk_type,
    V.owlThing]
  rw [typ_meta mk_cls (by decide)]
  refine ⟨fun i h => by cases h; rfl, fun y hy => ?_⟩
  exact (cext1Ent_thing y).1 hy.2

theorem clsNothing1_holds : clsNothing1.Holds (model c β) := by
  intro σ _ a ha
  simp only [clsNothing1, List.mem_singleton] at ha; subst ha
  simp only [holds_tr, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf, Tm_ent, pk_type,
    V.owlNothing]
  rw [typ_meta mk_cls (by decide)]
  refine ⟨fun i h => by cases h; rfl, fun y hy => ?_⟩
  exact absurd ((typ_none (i := V.owlNothing) rfl y).2 hy.2) (typ_nothing y)

theorem clsNothing2_holds : clsNothing2.Holds (model c β) := by
  intro σ hb
  have h := hb (tr (v "x") Rules.rdfType (Rules.c V.owlNothing)) (by simp [clsNothing2])
  simp only [holds_tr, eval_v, eval_c, Rules.rdfType, valIRI_rdf, Tm_ent, pk_type, V.owlNothing,
    valIRI_owl] at h
  exact typ_nothing _ h

/-- The list of a `LIST` in the body, read off. -/
theorem list_of {σ : Var → E c} {r : Rule} (hb : ∀ a ∈ r.body, a.holds (model c β) σ)
    {s : String} {n : Nat} (hn : 1 ≤ n) {h : Term} (hsub : ∀ a ∈ Rules.LIST "L" h (idx s n), a ∈ r.body)
    {l : List (E c)} (hl : h.eval (model c β) σ = listVal c l) :
    l = (List.range n).map fun k => σ (.i s (k + 1)) := by
  have hL := LIST_val σ hb (idx_ne_nil hn) hsub
  rw [idx_eval, hl] at hL
  exact (listVal_ne_nil_lst hL).1

theorem clsInt1_holds (n : Nat) (hn : 1 ≤ n) : (clsInt1 n).Holds (model c β) := by
  intro σ hb a ha
  simp only [clsInt1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "c") (Rules.owl "intersectionOf") (v "x")) (by simp [clsInt1])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_int] at h1
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb hn (h := v "x") (fun a ha => by
    simp only [clsInt1, List.mem_append]; exact Or.inl (Or.inr ha)) hx
  subst this
  simp only [holds_tr, eval_v, eval_c, Rules.rdfType, valIRI_rdf, Tm_ent, pk_type]
  refine (hl _).2 fun e he => ?_
  obtain ⟨k, hk, rfl⟩ := mem_idx_eval he
  exact hb (tr (v "y") Rules.rdfType (vi "c" (k + 1))) (by
    simp only [clsInt1, List.mem_append, List.mem_map]
    exact Or.inr ⟨vi "c" (k + 1), by simp [Rules.idx]; exact ⟨k, hk, rfl⟩, rfl⟩)

theorem clsInt2_holds (n : Nat) (hn : 1 ≤ n) : (clsInt2 n).Holds (model c β) := by
  intro σ hb a ha
  simp only [clsInt2, List.mem_map] at ha
  obtain ⟨ck, hck, rfl⟩ := ha
  have h1 := hb (tr (v "c") (Rules.owl "intersectionOf") (v "x")) (by simp [clsInt2])
  have h2 := hb (tr (v "y") Rules.rdfType (v "c")) (by simp [clsInt2])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_int] at h1
  simp only [holds_tr, eval_v, eval_c, Rules.rdfType, valIRI_rdf, Tm_ent, pk_type] at h2 ⊢
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb hn (h := v "x") (fun a ha => by
    simp only [clsInt2, List.mem_append]; exact Or.inl (Or.inr ha)) hx
  subst this
  simp only [Rules.idx, List.mem_map, List.mem_range] at hck
  obtain ⟨k', hk', hk⟩ := hck
  simp only [Rules.vi, Term.var.injEq, Var.i.injEq, true_and] at hk
  subst hk
  exact (hl _).1 h2 _ (List.mem_map.2 ⟨k', List.mem_range.2 hk', rfl⟩)

theorem clsUni_holds (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) : (clsUni n i).Holds (model c β) := by
  intro σ hb a ha
  simp only [clsUni, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "c") (Rules.owl "unionOf") (v "x")) (by simp [clsUni])
  have h2 := hb (tr (v "y") Rules.rdfType (vi "c" i)) (by simp [clsUni])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_uni] at h1
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.rdfType, valIRI_rdf, Tm_ent, pk_type] at h2 ⊢
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb (s := "c") (n := n) (by omega) (h := v "x") (fun a ha => by
    simp only [clsUni, List.mem_append]; exact Or.inl (Or.inr ha)) hx
  subst this
  refine (hl _).2 ⟨_, List.mem_map.2 ⟨i - 1, List.mem_range.2 (by omega), rfl⟩, ?_⟩
  rw [Nat.sub_add_cancel hi]; exact h2

theorem clsCom_holds : clsCom.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (vi "c" 1) (Rules.owl "complementOf") (vi "c" 2)) (by simp [clsCom])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [clsCom])
  have h3 := hb (tr (v "x") Rules.rdfType (vi "c" 2)) (by simp [clsCom])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf,
    Tm_ent, pk_com, pk_type] at h1 h2 h3
  exact h1 _ ⟨h2, h3⟩

theorem clsSvf1_holds : clsSvf1.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsSvf1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "someValuesFrom") (v "y")) (by simp [clsSvf1])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsSvf1])
  have h3 := hb (tr (v "u") (v "p") (v "v")) (by simp [clsSvf1])
  have h4 := hb (tr (v "v") Rules.rdfType (v "y")) (by simp [clsSvf1])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.onProperty, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_svf, pk_onProp, pk_type] at h1 h2 h3 h4 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' ⊢; cases hx'
  have hP := rProp_isProp hw hp
  exact (svf_cx hw hs hp _).2 ⟨_, (Tm_prop hP _ _).1 h3, h4⟩

theorem clsSvf2_holds : clsSvf2.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsSvf2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "someValuesFrom") (Rules.c V.owlThing)) (by simp [clsSvf2])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsSvf2])
  have h3 := hb (tr (v "u") (v "p") (v "v")) (by simp [clsSvf2])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.onProperty, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_svf, pk_onProp, pk_type, V.owlThing] at h1 h2 h3 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' ⊢; cases hx'
  have hP := svf_thing_obj hw hs hp
  have h3' := (Tm_prop (Or.inl hP) _ _).1 h3
  obtain ⟨-, y, -, hy⟩ := pext_obj hP h3'
  refine (svf_cx hw hs hp _).2 ⟨_, h3', ?_⟩
  rw [show IRI.owl "Thing" = V.owlThing from rfl, typ_thing, hy]; trivial

theorem clsAvf_holds : clsAvf.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsAvf, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "allValuesFrom") (v "y")) (by simp [clsAvf])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsAvf])
  have h3 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsAvf])
  have h4 := hb (tr (v "u") (v "p") (v "v")) (by simp [clsAvf])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.onProperty, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_avf, pk_onProp, pk_type] at h1 h2 h3 h4 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' h3; cases hx'
  exact ((avf_cx hw hs hp _).1 h3).2 _ ((Tm_prop (rProp_isProp hw hp) _ _).1 h4)

theorem clsHv1_holds : clsHv1.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsHv1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "hasValue") (v "y")) (by simp [clsHv1])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsHv1])
  have h3 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsHv1])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.onProperty, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_hv, pk_onProp, pk_type] at h1 h2 h3 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' h3; cases hx'
  exact (Tm_prop (rProp_isProp hw hp) _ _).2 ((hv_cx hs hp _).1 h3)

theorem clsHv2_holds : clsHv2.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsHv2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "hasValue") (v "y")) (by simp [clsHv2])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsHv2])
  have h3 := hb (tr (v "u") (v "p") (v "y")) (by simp [clsHv2])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.onProperty, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_hv, pk_onProp, pk_type] at h1 h2 h3 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' ⊢; cases hx'
  exact (hv_cx hs hp _).2 ((Tm_prop (rProp_isProp hw hp) _ _).1 h3)

theorem clsMaxc1_holds (hsep : c.D.SeparatesCards) : clsMaxc1.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "maxCardinality") (nn 0)) (by simp [clsMaxc1])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxc1])
  have h3 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxc1])
  have h4 := hb (tr (v "u") (v "p") (v "y")) (by simp [clsMaxc1])
  simp only [holds_tr, eval_v, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    valIRI_owl, valIRI_rdf, Tm_ent, pk_maxc, pk_onProp, pk_type] at h1 h2 h3 h4
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' h3; cases hx'
  obtain ⟨n, hn, he, hcx⟩ := maxc_cx hw hs hp
  have := nn_le_one (Nat.zero_le 1) hn hsep he; subst this
  exact ((hcx _).1 h3).2 _ ((Tm_prop (rProp_isProp hw hp) _ _).1 h4)

theorem clsMaxc2_holds (hsep : c.D.SeparatesCards) : clsMaxc2.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsMaxc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "maxCardinality") (nn 1)) (by simp [clsMaxc2])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxc2])
  have h3 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxc2])
  have h4 := hb (tr (v "u") (v "p") (vi "y" 1)) (by simp [clsMaxc2])
  have h5 := hb (tr (v "u") (v "p") (vi "y" 2)) (by simp [clsMaxc2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    Rules.sameAs, valIRI_owl, valIRI_rdf, Tm_ent, pk_maxc, pk_onProp, pk_type, pk_same] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  rw [hx] at hx' h3; cases hx'
  obtain ⟨n, hn, he, hcx⟩ := maxc_cx hw hs hp
  have := nn_le_one (Nat.le_refl 1) hn hsep he; subst this
  have hP := rProp_isProp hw hp
  exact ((hcx _).1 h3).2 _ _ ((Tm_prop hP _ _).1 h4) ((Tm_prop hP _ _).1 h5)

theorem clsMaxqc1_holds (hsep : c.D.SeparatesCards) : clsMaxqc1.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 0)) (by simp [clsMaxqc1])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxqc1])
  have h3 := hb (tr (v "x") (Rules.owl "onClass") (v "c")) (by simp [clsMaxqc1])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxqc1])
  have h5 := hb (tr (v "u") (v "p") (v "y")) (by simp [clsMaxqc1])
  have h6 := hb (tr (v "y") Rules.rdfType (v "c")) (by simp [clsMaxqc1])
  simp only [holds_tr, eval_v, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onClass, pk_type] at h1 h2 h3 h4 h5 h6
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hP, hcx⟩ := maxqc_cx hw hs hp hc
  have := nn_le_one (Nat.zero_le 1) hn hsep he; subst this
  exact ((hcx _).1 h4).2 _ ⟨(Tm_prop (Or.inl hP) _ _).1 h5, h6⟩

theorem clsMaxqc2_holds (hsep : c.D.SeparatesCards) : clsMaxqc2.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 0)) (by simp [clsMaxqc2])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxqc2])
  have h3 := hb (tr (v "x") (Rules.owl "onClass") (Rules.c V.owlThing)) (by simp [clsMaxqc2])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxqc2])
  have h5 := hb (tr (v "u") (v "p") (v "y")) (by simp [clsMaxqc2])
  simp only [holds_tr, eval_v, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onClass, pk_type, V.owlThing] at h1 h2 h3 h4 h5
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hP, hcx⟩ := maxqc_cx hw hs hp hc
  have := nn_le_one (Nat.zero_le 1) hn hsep he; subst this
  have h5' := (Tm_prop (Or.inl hP) _ _).1 h5
  obtain ⟨-, y, -, hy⟩ := pext_obj hP h5'
  refine ((hcx _).1 h4).2 _ ⟨h5', ?_⟩
  rw [show IRI.owl "Thing" = V.owlThing from rfl, typ_thing, hy]; trivial

theorem clsMaxqc3_holds (hsep : c.D.SeparatesCards) : clsMaxqc3.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsMaxqc3, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 1)) (by simp [clsMaxqc3])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxqc3])
  have h3 := hb (tr (v "x") (Rules.owl "onClass") (v "c")) (by simp [clsMaxqc3])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxqc3])
  have h5 := hb (tr (v "u") (v "p") (vi "y" 1)) (by simp [clsMaxqc3])
  have h6 := hb (tr (vi "y" 1) Rules.rdfType (v "c")) (by simp [clsMaxqc3])
  have h7 := hb (tr (v "u") (v "p") (vi "y" 2)) (by simp [clsMaxqc3])
  have h8 := hb (tr (vi "y" 2) Rules.rdfType (v "c")) (by simp [clsMaxqc3])
  simp only [holds_tr, eval_v, eval_vi, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    Rules.sameAs, valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onClass, pk_type,
    pk_same] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hP, hcx⟩ := maxqc_cx hw hs hp hc
  have := nn_le_one (Nat.le_refl 1) hn hsep he; subst this
  exact ((hcx _).1 h4).2 _ _ ⟨(Tm_prop (Or.inl hP) _ _).1 h5, h6⟩
    ⟨(Tm_prop (Or.inl hP) _ _).1 h7, h8⟩

theorem clsMaxqc4_holds (hsep : c.D.SeparatesCards) : clsMaxqc4.Holds (model c β) := by
  intro σ hb a ha
  simp only [clsMaxqc4, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 1)) (by simp [clsMaxqc4])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsMaxqc4])
  have h3 := hb (tr (v "x") (Rules.owl "onClass") (Rules.c V.owlThing)) (by simp [clsMaxqc4])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [clsMaxqc4])
  have h5 := hb (tr (v "u") (v "p") (vi "y" 1)) (by simp [clsMaxqc4])
  have h7 := hb (tr (v "u") (v "p") (vi "y" 2)) (by simp [clsMaxqc4])
  simp only [holds_tr, eval_v, eval_vi, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    Rules.sameAs, valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onClass, pk_type,
    pk_same, V.owlThing] at h1 h2 h3 h4 h5 h7 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hP, hcx⟩ := maxqc_cx hw hs hp hc
  have := nn_le_one (Nat.le_refl 1) hn hsep he; subst this
  have h5' := (Tm_prop (Or.inl hP) _ _).1 h5
  have h7' := (Tm_prop (Or.inl hP) _ _).1 h7
  obtain ⟨-, y1, -, hy1⟩ := pext_obj hP h5'
  obtain ⟨-, y2, -, hy2⟩ := pext_obj hP h7'
  have ht : IRI.owl "Thing" = V.owlThing := rfl
  refine ((hcx _).1 h4).2 _ _ ⟨h5', ?_⟩ ⟨h7', ?_⟩
  · rw [ht, typ_thing, hy1]; trivial
  · rw [ht, typ_thing, hy2]; trivial

theorem clsOo_holds (n : Nat) (hn : 1 ≤ n) : (clsOo n).Holds (model c β) := by
  intro σ hb a ha
  simp only [clsOo, List.mem_map] at ha
  obtain ⟨yk, hyk, rfl⟩ := ha
  have h1 := hb (tr (v "c") (Rules.owl "oneOf") (v "x")) (by simp [clsOo])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_oneOf] at h1
  simp only [holds_tr, eval_v, eval_c, Rules.rdfType, valIRI_rdf, Tm_ent, pk_type]
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb hn (h := v "x") (fun a ha => by
    simp only [clsOo, List.mem_append]; exact Or.inr ha) hx
  subst this
  simp only [Rules.idx, List.mem_map, List.mem_range] at hyk
  obtain ⟨k, hk, rfl⟩ := hyk
  exact hl _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

/-! ## Table 7 -/

theorem caxSco_holds : caxSco.Holds (model c β) := by
  intro σ hb a ha
  simp only [caxSco, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [caxSco])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [caxSco])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.sco, Rules.rdfType, valIRI_rdfs, valIRI_rdf,
    Tm_ent, pk_sco, pk_type] at h1 h2 ⊢
  exact h1 _ h2

theorem caxEqc1_holds : caxEqc1.Holds (model c β) := by
  intro σ hb a ha
  simp only [caxEqc1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [caxEqc1])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [caxEqc1])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.eqc, Rules.owl, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_eqc, pk_type] at h1 h2 ⊢
  exact (h1 _).1 h2

theorem caxEqc2_holds : caxEqc2.Holds (model c β) := by
  intro σ hb a ha
  simp only [caxEqc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [caxEqc2])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 2)) (by simp [caxEqc2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.eqc, Rules.owl, Rules.rdfType, valIRI_owl,
    valIRI_rdf, Tm_ent, pk_eqc, pk_type] at h1 h2 ⊢
  exact (h1 _).2 h2

theorem caxDw_holds : caxDw.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (vi "c" 1) (Rules.owl "disjointWith") (vi "c" 2)) (by simp [caxDw])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [caxDw])
  have h3 := hb (tr (v "x") Rules.rdfType (vi "c" 2)) (by simp [caxDw])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf,
    Tm_ent, pk_dw, pk_type] at h1 h2 h3
  exact h1 _ ⟨h2, h3⟩

theorem caxAdc_holds (n i j : Nat) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (caxAdc n i j).Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.rdfType (Rules.owl "AllDisjointClasses")) (by simp [caxAdc])
  have h2 := hb (tr (v "x") (Rules.owl "members") (v "y")) (by simp [caxAdc])
  have h3 := hb (tr (v "z") Rules.rdfType (vi "c" i)) (by simp [caxAdc])
  have h4 := hb (tr (v "z") Rules.rdfType (vi "c" j)) (by simp [caxAdc])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf,
    Tm_ent, pk_members, pk_type] at h1 h2 h3 h4
  rw [typ_meta mk_adc (by decide)] at h1
  obtain ⟨l, hx, hm, hd⟩ := h1
  obtain ⟨l', hx', hy⟩ := h2
  rw [hx] at hx'; cases hx'
  have := list_of hb (s := "c") (n := n) (by omega) (h := v "y") (fun a ha => by
    simp only [caxAdc, List.mem_append]; exact Or.inl (Or.inr ha)) hy
  subst this
  have hgi := getElem?_idx_eval σ "c" (show i - 1 < n by omega)
  have hgj := getElem?_idx_eval σ "c" (show j - 1 < n by omega)
  rw [Nat.sub_add_cancel hi] at hgi
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hgj
  exact hd (i - 1) (j - 1) _ _ (by omega) hgi hgj _
    ⟨(typ_of_nonMeta (hm _ (List.mem_of_getElem? hgi)) _).1 h3,
     (typ_of_nonMeta (hm _ (List.mem_of_getElem? hgj)) _).1 h4⟩

/-! ## Table 8 -/

theorem dtType1_holds (dt : IRI) : (dtType1 dt).Holds (model c β) := by
  intro σ _ a ha
  simp only [dtType1, List.mem_singleton] at ha; subst ha
  simp only [holds_tr, eval_c, Rules.rdfType, valIRI_rdf, valIRI_rdfs, Tm_ent, pk_type]
  rw [typ_meta mk_datatype (by decide)]; trivial

theorem dtType2_holds {lt : Literal} {dt : IRI} {v : c.D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : c.D.value lt = some v) (hs : c.D.InValueSpace dt v) : (dtType2 lt dt).Holds (model c β) := by
  intro σ _ a ha
  simp only [dtType2, List.mem_singleton] at ha; subst ha
  obtain ⟨hr, hm, hT, hN⟩ := rl_dt_reserved dt hdt
  simp only [holds_tr, eval_c, eval_lit, Rules.rdfType, valIRI_rdf, valIRI_res hr, Tm_ent, pk_type,
    litVal_some hv]
  rw [typ_none hm]
  refine ⟨hT, hN, Or.inl hr, ?_⟩
  unfold Interp.dt
  rcases hs with rfl | ⟨hn, hvs⟩
  · simp
  · split
    · trivial
    · simp [hn, hvs]

theorem dtEq_holds {lt₁ lt₂ : Literal} {v : c.D.Val} (h1 : c.D.value lt₁ = some v)
    (h2 : c.D.value lt₂ = some v) : (dtEq lt₁ lt₂).Holds (model c β) := by
  intro σ _ a ha
  simp only [dtEq, List.mem_singleton] at ha; subst ha
  simp only [holds_tr, eval_lit, Rules.sameAs, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_same,
    litVal_some h1, litVal_some h2]

theorem dtDiff_holds {lt₁ lt₂ : Literal} {v₁ v₂ : c.D.Val} (h1 : c.D.value lt₁ = some v₁)
    (h2 : c.D.value lt₂ = some v₂) (hne : v₁ ≠ v₂) : (dtDiff lt₁ lt₂).Holds (model c β) := by
  intro σ _ a ha
  simp only [dtDiff, List.mem_singleton] at ha; subst ha
  simp only [holds_tr, eval_lit, Rules.owl, eval_c, valIRI_owl, Tm_ent, pk_diff,
    litVal_some h1, litVal_some h2]
  intro h; simp only [Dom.dat.injEq, Sum.inl.injEq] at h; exact hne h

theorem dtNotType_holds {lt : Literal} {dt : IRI} {v : c.D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : c.D.value lt = some v) (hs : c.D.NotInValueSpace dt v) :
    (dtNotType lt dt).Holds (model c β) := by
  intro σ hb
  have h := hb (tr (Rules.lit lt) Rules.rdfType (Rules.c dt)) (by simp [dtNotType])
  obtain ⟨hr, hm, -, -⟩ := rl_dt_reserved dt hdt
  simp only [holds_tr, eval_c, eval_lit, Rules.rdfType, valIRI_rdf, valIRI_res hr, Tm_ent, pk_type,
    litVal_some hv] at h
  rw [typ_none hm] at h
  obtain ⟨-, -, -, h⟩ := h
  unfold Interp.dt at h
  have hL : dt ≠ V.rdfsLiteral := fun he => by
    have := c.D.ndt_literal; rw [← he, hs.1] at this; cases this
  simp only [hL, if_false, hs.1, if_true] at h
  obtain ⟨w, hw, hws⟩ := h
  simp only [Sum.inl.injEq] at hw
  subst hw
  exact hs.2 hws

/-! ## Table 9 -/

theorem scmCls_holds : scmCls.Holds (model c β) := by
  intro σ hb a ha
  have h := hb (tr (v "c") Rules.rdfType (Rules.owl "Class")) (by simp [scmCls])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf, Tm_ent,
    pk_type] at h
  rw [typ_meta mk_cls (by decide)] at h
  obtain ⟨hn, hobj⟩ := h
  simp only [scmCls, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp only [holds_tr, eval_v, eval_c, Rules.sco, Rules.eqc, Rules.owl, valIRI_owl, valIRI_rdfs,
      Tm_ent, pk_sco, pk_eqc, V.owlThing, V.owlNothing]
  · exact fun x h => h
  · exact fun _ => trivial
  · intro x hx
    rw [show IRI.owl "Thing" = V.owlThing from rfl, typ_thing]
    exact hobj _ ((typ_of_nonMeta hn x).1 hx)
  · intro x hx
    exact absurd hx (typ_nothing (c := c) x)

theorem scmSco_holds : scmSco.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmSco, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmSco])
  have h2 := hb (tr (vi "c" 2) Rules.sco (vi "c" 3)) (by simp [scmSco])
  simp only [holds_tr, eval_vi, eval_c, Rules.sco, valIRI_rdfs, Tm_ent, pk_sco] at h1 h2 ⊢
  exact fun x h => h2 x (h1 x h)

theorem scmEqc1_holds : scmEqc1.Holds (model c β) := by
  intro σ hb a ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [scmEqc1])
  simp only [holds_tr, eval_vi, eval_c, Rules.eqc, Rules.owl, valIRI_owl, Tm_ent, pk_eqc] at h1
  simp only [scmEqc1, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [holds_tr, eval_vi, eval_c, Rules.sco, valIRI_rdfs, Tm_ent, pk_sco]
  · exact fun x => (h1 x).1
  · exact fun x => (h1 x).2

theorem scmEqc2_holds : scmEqc2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmEqc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmEqc2])
  have h2 := hb (tr (vi "c" 2) Rules.sco (vi "c" 1)) (by simp [scmEqc2])
  simp only [holds_tr, eval_vi, eval_c, Rules.sco, valIRI_rdfs, Tm_ent, pk_sco] at h1 h2
  simp only [holds_tr, eval_vi, eval_c, Rules.eqc, Rules.owl, valIRI_owl, Tm_ent, pk_eqc]
  exact fun x => ⟨h1 x, h2 x⟩

theorem scmOp_holds : scmOp.Holds (model c β) := by
  intro σ hb a ha
  have h := hb (tr (v "p") Rules.rdfType (Rules.owl "ObjectProperty")) (by simp [scmOp])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf, Tm_ent,
    pk_type] at h
  rw [typ_meta mk_objProp (by decide)] at h
  simp only [scmOp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [holds_tr, eval_v, eval_c, Rules.spo, Rules.eqp, Rules.owl, valIRI_owl, valIRI_rdfs,
      Tm_ent, pk_spo, pk_eqp]
  · exact ⟨Or.inl h, Or.inl h, fun _ _ h => h⟩
  · exact ⟨Or.inl h, Or.inl h, by simp⟩

theorem scmDp_holds : scmDp.Holds (model c β) := by
  intro σ hb a ha
  have h := hb (tr (v "p") Rules.rdfType (Rules.owl "DatatypeProperty")) (by simp [scmDp])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, Rules.rdfType, valIRI_owl, valIRI_rdf, Tm_ent,
    pk_type] at h
  rw [typ_meta mk_dataProp (by decide)] at h
  simp only [scmDp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [holds_tr, eval_v, eval_c, Rules.spo, Rules.eqp, Rules.owl, valIRI_owl, valIRI_rdfs,
      Tm_ent, pk_spo, pk_eqp]
  · exact ⟨Or.inr h, Or.inr h, fun _ _ h => h⟩
  · exact ⟨Or.inr h, Or.inr h, by simp⟩

theorem scmSpo_holds : scmSpo.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmSpo, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmSpo])
  have h2 := hb (tr (vi "p" 2) Rules.spo (vi "p" 3)) (by simp [scmSpo])
  simp only [holds_tr, eval_vi, eval_c, Rules.spo, valIRI_rdfs, Tm_ent, pk_spo] at h1 h2 ⊢
  exact ⟨h1.1, h2.2.1, fun a b h => h2.2.2 a b (h1.2.2 a b h)⟩

theorem scmEqp1_holds : scmEqp1.Holds (model c β) := by
  intro σ hb a ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [scmEqp1])
  simp only [holds_tr, eval_vi, eval_c, Rules.eqp, Rules.owl, valIRI_owl, Tm_ent, pk_eqp] at h1
  simp only [scmEqp1, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;>
    simp only [holds_tr, eval_vi, eval_c, Rules.spo, valIRI_rdfs, Tm_ent, pk_spo]
  · exact ⟨h1.1, h1.2.1, fun a b => (h1.2.2 a b).1⟩
  · exact ⟨h1.2.1, h1.1, fun a b => (h1.2.2 a b).2⟩

theorem scmEqp2_holds : scmEqp2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmEqp2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmEqp2])
  have h2 := hb (tr (vi "p" 2) Rules.spo (vi "p" 1)) (by simp [scmEqp2])
  simp only [holds_tr, eval_vi, eval_c, Rules.spo, valIRI_rdfs, Tm_ent, pk_spo] at h1 h2
  simp only [holds_tr, eval_vi, eval_c, Rules.eqp, Rules.owl, valIRI_owl, Tm_ent, pk_eqp]
  exact ⟨h1.1, h1.2.1, fun a b => ⟨h1.2.2 a b, h2.2.2 a b⟩⟩

theorem scmDom1_holds : scmDom1.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmDom1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.dom (vi "c" 1)) (by simp [scmDom1])
  have h2 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmDom1])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.dom, Rules.sco, valIRI_rdfs, Tm_ent, pk_dom,
    pk_sco] at h1 h2 ⊢
  exact ⟨h1.1, fun a b h => h2 _ (h1.2 a b h)⟩

theorem scmDom2_holds : scmDom2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmDom2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 2) Rules.dom (v "c")) (by simp [scmDom2])
  have h2 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmDom2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.dom, Rules.spo, valIRI_rdfs, Tm_ent, pk_dom,
    pk_spo] at h1 h2 ⊢
  exact ⟨h2.1, fun a b h => h1.2 a b (h2.2.2 a b h)⟩

theorem scmRng1_holds : scmRng1.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmRng1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.rng (vi "c" 1)) (by simp [scmRng1])
  have h2 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmRng1])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.rng, Rules.sco, valIRI_rdfs, Tm_ent, pk_rng,
    pk_sco] at h1 h2 ⊢
  exact ⟨h1.1, fun a b h => h2 _ (h1.2 a b h)⟩

theorem scmRng2_holds : scmRng2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmRng2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 2) Rules.rng (v "c")) (by simp [scmRng2])
  have h2 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmRng2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.rng, Rules.spo, valIRI_rdfs, Tm_ent, pk_rng,
    pk_spo] at h1 h2 ⊢
  exact ⟨h2.1, fun a b h => h1.2 a b (h2.2.2 a b h)⟩

theorem scmHv_holds : scmHv.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmHv, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) (Rules.owl "hasValue") (v "i")) (by simp [scmHv])
  have h2 := hb (tr (vi "c" 1) Rules.onProperty (vi "p" 1)) (by simp [scmHv])
  have h3 := hb (tr (vi "c" 2) (Rules.owl "hasValue") (v "i")) (by simp [scmHv])
  have h4 := hb (tr (vi "c" 2) Rules.onProperty (vi "p" 2)) (by simp [scmHv])
  have h5 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmHv])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.onProperty, Rules.spo, Rules.sco,
    valIRI_owl, valIRI_rdfs, Tm_ent, pk_hv, pk_onProp, pk_spo, pk_sco] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R1, hx1, -, hs1⟩ := h1
  obtain ⟨R1', hx1', -, hp1⟩ := h2
  obtain ⟨R2, hx2, -, hs2⟩ := h3
  obtain ⟨R2', hx2', -, hp2⟩ := h4
  rw [hx1] at hx1' ⊢; rw [hx2] at hx2' ⊢; cases hx1'; cases hx2'
  intro x hx
  exact (hv_cx hs2 hp2 x).2 (h5.2.2 _ _ ((hv_cx hs1 hp1 x).1 hx))

theorem scmSvf1_holds : scmSvf1.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmSvf1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) (Rules.owl "someValuesFrom") (vi "y" 1)) (by simp [scmSvf1])
  have h2 := hb (tr (vi "c" 1) Rules.onProperty (v "p")) (by simp [scmSvf1])
  have h3 := hb (tr (vi "c" 2) (Rules.owl "someValuesFrom") (vi "y" 2)) (by simp [scmSvf1])
  have h4 := hb (tr (vi "c" 2) Rules.onProperty (v "p")) (by simp [scmSvf1])
  have h5 := hb (tr (vi "y" 1) Rules.sco (vi "y" 2)) (by simp [scmSvf1])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.onProperty, Rules.sco,
    valIRI_owl, valIRI_rdfs, Tm_ent, pk_svf, pk_onProp, pk_sco] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R1, hx1, hw1, hs1⟩ := h1
  obtain ⟨R1', hx1', -, hp1⟩ := h2
  obtain ⟨R2, hx2, hw2, hs2⟩ := h3
  obtain ⟨R2', hx2', -, hp2⟩ := h4
  rw [hx1] at hx1' ⊢; rw [hx2] at hx2' ⊢; cases hx1'; cases hx2'
  intro x hx
  obtain ⟨w, hw, ht⟩ := (svf_cx hw1 hs1 hp1 x).1 hx
  exact (svf_cx hw2 hs2 hp2 x).2 ⟨w, hw, h5 _ ht⟩

theorem scmSvf2_holds : scmSvf2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmSvf2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) (Rules.owl "someValuesFrom") (v "y")) (by simp [scmSvf2])
  have h2 := hb (tr (vi "c" 1) Rules.onProperty (vi "p" 1)) (by simp [scmSvf2])
  have h3 := hb (tr (vi "c" 2) (Rules.owl "someValuesFrom") (v "y")) (by simp [scmSvf2])
  have h4 := hb (tr (vi "c" 2) Rules.onProperty (vi "p" 2)) (by simp [scmSvf2])
  have h5 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmSvf2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.onProperty, Rules.spo, Rules.sco,
    valIRI_owl, valIRI_rdfs, Tm_ent, pk_svf, pk_onProp, pk_spo, pk_sco] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R1, hx1, hw1, hs1⟩ := h1
  obtain ⟨R1', hx1', -, hp1⟩ := h2
  obtain ⟨R2, hx2, hw2, hs2⟩ := h3
  obtain ⟨R2', hx2', -, hp2⟩ := h4
  rw [hx1] at hx1' ⊢; rw [hx2] at hx2' ⊢; cases hx1'; cases hx2'
  intro x hx
  obtain ⟨w, hw, ht⟩ := (svf_cx hw1 hs1 hp1 x).1 hx
  exact (svf_cx hw2 hs2 hp2 x).2 ⟨w, h5.2.2 _ _ hw, ht⟩

theorem scmAvf1_holds : scmAvf1.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmAvf1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) (Rules.owl "allValuesFrom") (vi "y" 1)) (by simp [scmAvf1])
  have h2 := hb (tr (vi "c" 1) Rules.onProperty (v "p")) (by simp [scmAvf1])
  have h3 := hb (tr (vi "c" 2) (Rules.owl "allValuesFrom") (vi "y" 2)) (by simp [scmAvf1])
  have h4 := hb (tr (vi "c" 2) Rules.onProperty (v "p")) (by simp [scmAvf1])
  have h5 := hb (tr (vi "y" 1) Rules.sco (vi "y" 2)) (by simp [scmAvf1])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.onProperty, Rules.sco,
    valIRI_owl, valIRI_rdfs, Tm_ent, pk_avf, pk_onProp, pk_sco] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R1, hx1, hw1, hs1⟩ := h1
  obtain ⟨R1', hx1', -, hp1⟩ := h2
  obtain ⟨R2, hx2, hw2, hs2⟩ := h3
  obtain ⟨R2', hx2', -, hp2⟩ := h4
  rw [hx1] at hx1' ⊢; rw [hx2] at hx2' ⊢; cases hx1'; cases hx2'
  intro x hx
  obtain ⟨ho, hall⟩ := (avf_cx hw1 hs1 hp1 x).1 hx
  exact (avf_cx hw2 hs2 hp2 x).2 ⟨ho, fun w hw => h5 _ (hall w hw)⟩

theorem scmAvf2_holds : scmAvf2.Holds (model c β) := by
  intro σ hb a ha
  simp only [scmAvf2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) (Rules.owl "allValuesFrom") (v "y")) (by simp [scmAvf2])
  have h2 := hb (tr (vi "c" 1) Rules.onProperty (vi "p" 1)) (by simp [scmAvf2])
  have h3 := hb (tr (vi "c" 2) (Rules.owl "allValuesFrom") (v "y")) (by simp [scmAvf2])
  have h4 := hb (tr (vi "c" 2) Rules.onProperty (vi "p" 2)) (by simp [scmAvf2])
  have h5 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmAvf2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.owl, Rules.onProperty, Rules.spo, Rules.sco,
    valIRI_owl, valIRI_rdfs, Tm_ent, pk_avf, pk_onProp, pk_spo, pk_sco] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨R1, hx1, hw1, hs1⟩ := h1
  obtain ⟨R1', hx1', -, hp1⟩ := h2
  obtain ⟨R2, hx2, hw2, hs2⟩ := h3
  obtain ⟨R2', hx2', -, hp2⟩ := h4
  rw [hx1] at hx1' ⊢; rw [hx2] at hx2' ⊢; cases hx1'; cases hx2'
  intro x hx
  obtain ⟨ho, hall⟩ := (avf_cx hw2 hs2 hp2 x).1 hx
  exact (avf_cx hw1 hs1 hp1 x).2 ⟨ho, fun w hw => hall w (h5.2.2 _ _ hw)⟩

theorem scmInt_holds (n : Nat) (hn : 1 ≤ n) : (scmInt n).Holds (model c β) := by
  intro σ hb a ha
  simp only [scmInt, List.mem_map] at ha
  obtain ⟨ck, hck, rfl⟩ := ha
  have h1 := hb (tr (v "c") (Rules.owl "intersectionOf") (v "x")) (by simp [scmInt])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_int] at h1
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb hn (h := v "x") (fun a ha => by
    simp only [scmInt, List.mem_append]; exact Or.inr ha) hx
  subst this
  simp only [Rules.idx, List.mem_map, List.mem_range] at hck
  obtain ⟨k, hk, rfl⟩ := hck
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.sco, valIRI_rdfs, Tm_ent, pk_sco]
  exact fun x hx => (hl x).1 hx _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

theorem scmUni_holds (n : Nat) (hn : 1 ≤ n) : (scmUni n).Holds (model c β) := by
  intro σ hb a ha
  simp only [scmUni, List.mem_map] at ha
  obtain ⟨ck, hck, rfl⟩ := ha
  have h1 := hb (tr (v "c") (Rules.owl "unionOf") (v "x")) (by simp [scmUni])
  simp only [holds_tr, eval_v, eval_c, Rules.owl, valIRI_owl, Tm_ent, pk_uni] at h1
  obtain ⟨l, hx, hl⟩ := h1
  have := list_of hb hn (h := v "x") (fun a ha => by
    simp only [scmUni, List.mem_append]; exact Or.inr ha) hx
  subst this
  simp only [Rules.idx, List.mem_map, List.mem_range] at hck
  obtain ⟨k, hk, rfl⟩ := hck
  simp only [holds_tr, eval_v, eval_vi, eval_c, Rules.sco, valIRI_rdfs, Tm_ent, pk_sco]
  exact fun x hx => (hl x).2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, hx⟩

/-! ## The two rules of `RLTheoryData` -/

theorem clsMaxdqc1_holds (hsep : c.D.SeparatesCards) : Rules.clsMaxdqc1.Holds (model c β) := by
  intro σ hb
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 0)) (by simp [Rules.clsMaxdqc1])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [Rules.clsMaxdqc1])
  have h3 := hb (tr (v "x") (Rules.owl "onDataRange") (v "d")) (by simp [Rules.clsMaxdqc1])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [Rules.clsMaxdqc1])
  have h5 := hb (tr (v "u") (v "p") (v "y")) (by simp [Rules.clsMaxdqc1])
  have h6 := hb (tr (v "y") Rules.rdfType (v "d")) (by simp [Rules.clsMaxdqc1])
  simp only [holds_tr, eval_v, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onDR, pk_type] at h1 h2 h3 h4 h5 h6
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hcx⟩ := maxdqc_cx hw hs hp hc
  have := nn_le_one (Nat.zero_le 1) hn hsep he; subst this
  exact ((hcx _).1 h4).2 _ ⟨(Tm_prop (rProp_isProp hw hp) _ _).1 h5, h6⟩

theorem clsMaxdqc2_holds (hsep : c.D.SeparatesCards) : Rules.clsMaxdqc2.Holds (model c β) := by
  intro σ hb a ha
  simp only [Rules.clsMaxdqc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") (Rules.owl "maxQualifiedCardinality") (nn 1)) (by simp [Rules.clsMaxdqc2])
  have h2 := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [Rules.clsMaxdqc2])
  have h3 := hb (tr (v "x") (Rules.owl "onDataRange") (v "d")) (by simp [Rules.clsMaxdqc2])
  have h4 := hb (tr (v "u") Rules.rdfType (v "x")) (by simp [Rules.clsMaxdqc2])
  have h5 := hb (tr (v "u") (v "p") (vi "y" 1)) (by simp [Rules.clsMaxdqc2])
  have h6 := hb (tr (vi "y" 1) Rules.rdfType (v "d")) (by simp [Rules.clsMaxdqc2])
  have h7 := hb (tr (v "u") (v "p") (vi "y" 2)) (by simp [Rules.clsMaxdqc2])
  have h8 := hb (tr (vi "y" 2) Rules.rdfType (v "d")) (by simp [Rules.clsMaxdqc2])
  simp only [holds_tr, eval_v, eval_vi, eval_c, eval_nn, Rules.owl, Rules.onProperty, Rules.rdfType,
    Rules.sameAs, valIRI_owl, valIRI_rdf, Tm_ent, pk_maxqc, pk_onProp, pk_onDR, pk_type,
    pk_same] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  obtain ⟨R, hx, hw, hs⟩ := h1
  obtain ⟨R', hx', -, hp⟩ := h2
  obtain ⟨R'', hx'', -, hc⟩ := h3
  rw [hx] at hx' hx'' h4; cases hx'; cases hx''
  obtain ⟨n, hn, he, hcx⟩ := maxdqc_cx hw hs hp hc
  have := nn_le_one (Nat.le_refl 1) hn hsep he; subst this
  have hP := rProp_isProp hw hp
  exact ((hcx _).1 h4).2 _ _ ⟨(Tm_prop hP _ _).1 h5, h6⟩ ⟨(Tm_prop hP _ _).1 h7, h8⟩

/-! ## The tables and the rule sets -/

/-- The structure satisfies Tables 4-9, when every kept object is named. -/
theorem tables_hold (hsep : c.D.SeparatesCards) (hkn : ∀ o, c.keep o → c.J.named o) :
    Pinned.Rules.Tables c.D (model c β) :=
  ⟨⟨eqRef_holds, eqSym_holds, eqTrans_holds, eqRepS_holds, eqRepP_holds, eqRepO_holds,
     eqDiff1_holds, fun n i j h1 h2 h3 => eqDiff2_holds n i j h1 h2 h3,
     fun n i j h1 h2 h3 => eqDiff3_holds n i j h1 h2 h3⟩,
   ⟨fun ap _ => prpAp_holds ap, prpDom_holds, prpRng_holds, prpFp_holds, prpIfp_holds,
     prpIrp_holds, prpSymp_holds, prpAsyp_holds, prpTrp_holds, prpSpo1_holds,
     fun n hn => prpSpo2_holds n hn, prpEqp1_holds, prpEqp2_holds, prpPdw_holds,
     fun n i j h1 h2 h3 => prpAdp_holds n i j h1 h2 h3, prpInv1_holds, prpInv2_holds,
     fun n hn => prpKey_holds hkn n hn, prpNpa1_holds, prpNpa2_holds⟩,
   ⟨clsThing_holds, clsNothing1_holds, clsNothing2_holds, fun n hn => clsInt1_holds n hn,
     fun n hn => clsInt2_holds n hn, fun n i h1 h2 => clsUni_holds n i h1 h2, clsCom_holds,
     clsSvf1_holds, clsSvf2_holds, clsAvf_holds, clsHv1_holds, clsHv2_holds,
     clsMaxc1_holds hsep, clsMaxc2_holds hsep, clsMaxqc1_holds hsep, clsMaxqc2_holds hsep,
     clsMaxqc3_holds hsep, clsMaxqc4_holds hsep, fun n hn => clsOo_holds n hn⟩,
   ⟨caxSco_holds, caxEqc1_holds, caxEqc2_holds, caxDw_holds,
     fun n i j h1 h2 h3 => caxAdc_holds n i j h1 h2 h3⟩,
   ⟨fun dt _ => dtType1_holds dt, fun _ _ _ h1 h2 h3 => dtType2_holds h1 h2 h3,
     fun _ _ _ h1 h2 => dtEq_holds h1 h2, fun _ _ _ _ h1 h2 h3 => dtDiff_holds h1 h2 h3,
     fun _ _ _ h1 h2 h3 => dtNotType_holds h1 h2 h3⟩,
   ⟨scmCls_holds, scmSco_holds, scmEqc1_holds, scmEqc2_holds, scmOp_holds, scmDp_holds,
     scmSpo_holds, scmEqp1_holds, scmEqp2_holds, scmDom1_holds, scmDom2_holds, scmRng1_holds,
     scmRng2_holds, scmHv_holds, scmSvf1_holds, scmSvf2_holds, scmAvf1_holds, scmAvf2_holds,
     fun n hn => scmInt_holds n hn, fun n hn => scmUni_holds n hn⟩⟩

/-- So the structure is a model of R. -/
theorem models_RLTheory (hsep : c.D.SeparatesCards) (hkn : ∀ o, c.keep o → c.J.named o)
    (ρ : Var → E c) : ∀ φ, RLTheory c.D φ → φ.sat (model c β) ρ :=
  (Pinned.Rules.models_RLTheory_iff c.D (model c β) ρ).2 (tables_hold hsep hkn)

/-- Every rule other than prp-key holds, whatever objects are kept. -/
theorem holds_ne_key (hsep : c.D.SeparatesCards) :
    ∀ (nm : RuleName) (r : Rule), nm ≠ .prpKey → nm.Inst c.D r → r.Holds (model c β) := by
  intro nm r hne hr
  cases nm
  case prpKey => exact absurd rfl hne
  case eqRef => subst hr; exact eqRef_holds
  case eqSym => subst hr; exact eqSym_holds
  case eqTrans => subst hr; exact eqTrans_holds
  case eqRepS => subst hr; exact eqRepS_holds
  case eqRepP => subst hr; exact eqRepP_holds
  case eqRepO => subst hr; exact eqRepO_holds
  case eqDiff1 => subst hr; exact eqDiff1_holds
  case prpDom => subst hr; exact prpDom_holds
  case prpRng => subst hr; exact prpRng_holds
  case prpFp => subst hr; exact prpFp_holds
  case prpIfp => subst hr; exact prpIfp_holds
  case prpIrp => subst hr; exact prpIrp_holds
  case prpSymp => subst hr; exact prpSymp_holds
  case prpAsyp => subst hr; exact prpAsyp_holds
  case prpTrp => subst hr; exact prpTrp_holds
  case prpSpo1 => subst hr; exact prpSpo1_holds
  case prpEqp1 => subst hr; exact prpEqp1_holds
  case prpEqp2 => subst hr; exact prpEqp2_holds
  case prpPdw => subst hr; exact prpPdw_holds
  case prpInv1 => subst hr; exact prpInv1_holds
  case prpInv2 => subst hr; exact prpInv2_holds
  case prpNpa1 => subst hr; exact prpNpa1_holds
  case prpNpa2 => subst hr; exact prpNpa2_holds
  case clsThing => subst hr; exact clsThing_holds
  case clsNothing1 => subst hr; exact clsNothing1_holds
  case clsNothing2 => subst hr; exact clsNothing2_holds
  case clsCom => subst hr; exact clsCom_holds
  case clsSvf1 => subst hr; exact clsSvf1_holds
  case clsSvf2 => subst hr; exact clsSvf2_holds
  case clsAvf => subst hr; exact clsAvf_holds
  case clsHv1 => subst hr; exact clsHv1_holds
  case clsHv2 => subst hr; exact clsHv2_holds
  case caxSco => subst hr; exact caxSco_holds
  case caxEqc1 => subst hr; exact caxEqc1_holds
  case caxEqc2 => subst hr; exact caxEqc2_holds
  case caxDw => subst hr; exact caxDw_holds
  case scmCls => subst hr; exact scmCls_holds
  case scmSco => subst hr; exact scmSco_holds
  case scmEqc1 => subst hr; exact scmEqc1_holds
  case scmEqc2 => subst hr; exact scmEqc2_holds
  case scmOp => subst hr; exact scmOp_holds
  case scmDp => subst hr; exact scmDp_holds
  case scmSpo => subst hr; exact scmSpo_holds
  case scmEqp1 => subst hr; exact scmEqp1_holds
  case scmEqp2 => subst hr; exact scmEqp2_holds
  case scmDom1 => subst hr; exact scmDom1_holds
  case scmDom2 => subst hr; exact scmDom2_holds
  case scmRng1 => subst hr; exact scmRng1_holds
  case scmRng2 => subst hr; exact scmRng2_holds
  case scmHv => subst hr; exact scmHv_holds
  case scmSvf1 => subst hr; exact scmSvf1_holds
  case scmSvf2 => subst hr; exact scmSvf2_holds
  case scmAvf1 => subst hr; exact scmAvf1_holds
  case scmAvf2 => subst hr; exact scmAvf2_holds
  case clsMaxc1 => subst hr; exact clsMaxc1_holds hsep
  case clsMaxc2 => subst hr; exact clsMaxc2_holds hsep
  case clsMaxqc1 => subst hr; exact clsMaxqc1_holds hsep
  case clsMaxqc2 => subst hr; exact clsMaxqc2_holds hsep
  case clsMaxqc3 => subst hr; exact clsMaxqc3_holds hsep
  case clsMaxqc4 => subst hr; exact clsMaxqc4_holds hsep
  case eqDiff2 => obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr; exact eqDiff2_holds n i j h1 h2 h3
  case eqDiff3 => obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr; exact eqDiff3_holds n i j h1 h2 h3
  case prpAdp => obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr; exact prpAdp_holds n i j h1 h2 h3
  case caxAdc => obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr; exact caxAdc_holds n i j h1 h2 h3
  case prpSpo2 => obtain ⟨n, hn, rfl⟩ := hr; exact prpSpo2_holds n hn
  case clsInt1 => obtain ⟨n, hn, rfl⟩ := hr; exact clsInt1_holds n hn
  case clsInt2 => obtain ⟨n, hn, rfl⟩ := hr; exact clsInt2_holds n hn
  case clsOo => obtain ⟨n, hn, rfl⟩ := hr; exact clsOo_holds n hn
  case scmInt => obtain ⟨n, hn, rfl⟩ := hr; exact scmInt_holds n hn
  case scmUni => obtain ⟨n, hn, rfl⟩ := hr; exact scmUni_holds n hn
  case clsUni => obtain ⟨n, i, h1, h2, rfl⟩ := hr; exact clsUni_holds n i h1 h2
  case prpAp => obtain ⟨ap, -, rfl⟩ := hr; exact prpAp_holds ap
  case dtType1 => obtain ⟨dt, -, rfl⟩ := hr; exact dtType1_holds dt
  case dtType2 => obtain ⟨lt, dt, v, h1, h2, h3, rfl⟩ := hr; exact dtType2_holds h1 h2 h3
  case dtNotType => obtain ⟨lt, dt, v, h1, h2, h3, rfl⟩ := hr; exact dtNotType_holds h1 h2 h3
  case dtEq => obtain ⟨lt₁, lt₂, v, h1, h2, rfl⟩ := hr; exact dtEq_holds h1 h2
  case dtDiff => obtain ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩ := hr; exact dtDiff_holds h1 h2 h3

/-- The rules with the two data rules of `RLTheoryData`. -/
theorem models_RLTheoryData (hsep : c.D.SeparatesCards) (hkn : ∀ o, c.keep o → c.J.named o)
    (ρ : Var → E c) : ∀ φ, RLTheoryData c.D φ → φ.sat (model c β) ρ := by
  rintro φ (h | rfl | rfl)
  · exact models_RLTheory hsep hkn ρ φ h
  · exact (Rule.sat_toFormula Rules.clsMaxdqc1 (model c β) ρ).2 (clsMaxdqc1_holds hsep)
  · exact (Rule.sat_toFormula Rules.clsMaxdqc2 (model c β) ρ).2 (clsMaxdqc2_holds hsep)

/-- The guarded rule set, whatever objects are kept. -/
theorem models_RLTheoryGuarded (hsep : c.D.SeparatesCards) (ρ : Var → E c) :
    ∀ φ, RLTheoryGuarded c.D φ → φ.sat (model c β) ρ := by
  rintro φ (⟨nm, r, hne, hr, rfl⟩ | ⟨mask, hm, rfl⟩)
  · exact (Rule.sat_toFormula r (model c β) ρ).2 (holds_ne_key hsep nm r hne hr)
  · exact (Rule.sat_toFormula (Rules.prpKeyNamed mask) (model c β) ρ).2 (prpKeyNamed_holds mask hm)

end Sound
end Full
end OwlRlPr1
