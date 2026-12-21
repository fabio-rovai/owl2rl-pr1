import OwlRlPr1.Full.Pinned.Rules

/-!
# The rules, read as implications in a structure

For the completeness proof every rule is used as a semantic implication in
a first-order structure `M` that satisfies it: one lemma per rule (and per
head atom where a rule has several), with the rule's variables bound to
elements of `M`. The list rules are stated over `ListSem`, the meaning of
`LIST[c, e1, ..., en]` (Table 3): `listGo_holds` supplies the fresh cell
variables of the expansion.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open Rules

variable {M : Structure}

/-- The constant of an IRI. -/
abbrev cI (M : Structure) (i : IRI) : M.D := M.const (.iri i)

/-- `LIST[c, e1, ..., en]` holds in `M` for the elements `es`, n ≥ 1. -/
def ListSem (M : Structure) : M.D → List M.D → Prop
  | _, [] => False
  | c, [e] => M.T c (cI M (.rdf "first")) e ∧ M.T c (cI M (.rdf "rest")) (cI M (.rdf "nil"))
  | c, e :: e' :: es => M.T c (cI M (.rdf "first")) e ∧
      ∃ c', M.T c (cI M (.rdf "rest")) c' ∧ ListSem M c' (e' :: es)

theorem ListSem.ne_nil {c : M.D} {es : List M.D} (h : ListSem M c es) : es ≠ [] := by
  rintro rfl; exact h

/-- `σ` with the cell variables of `tag` sent by `τ`. -/
def withCells (σ : Var → M.D) (tag : String) (τ : Nat → M.D) : Var → M.D := fun w =>
  match w with
  | .cell t j => if t = tag then τ j else σ w
  | _ => σ w

/-- A term that is not a cell variable. -/
def NoCell : Term → Prop
  | .var (.cell _ _) => False
  | _ => True

theorem eval_withCells {σ : Var → M.D} {tag : String} {τ : Nat → M.D} :
    ∀ {t : Term}, NoCell t → t.eval M (withCells σ tag τ) = t.eval M σ
  | .var (.v _), _ => rfl
  | .var (.i _ _), _ => rfl
  | .var (.bn _), _ => rfl
  | .const _, _ => rfl

theorem holds_withCells {σ : Var → M.D} {tag : String} {τ : Nat → M.D} {a : Atom}
    (hs : NoCell a.s) (hp : NoCell a.p) (ho : NoCell a.o) :
    a.holds M (withCells σ tag τ) ↔ a.holds M σ := by
  simp only [Atom.holds, eval_withCells hs, eval_withCells hp, eval_withCells ho]

/-- The cells of the expansion of `LIST` exist. -/
theorem listGo_holds (σ : Var → M.D) (tag : String) :
    ∀ (es : List Term) (k : Nat) (h : Term) (τ₀ : Nat → M.D),
      (∀ e ∈ es, NoCell e) →
      (∀ τ : Nat → M.D, (∀ i, i < k → τ i = τ₀ i) →
        h.eval M (withCells σ tag τ) = h.eval M (withCells σ tag τ₀)) →
      ListSem M (h.eval M (withCells σ tag τ₀)) (es.map (·.eval M σ)) →
      ∃ τ : Nat → M.D, (∀ i, i < k → τ i = τ₀ i) ∧
        ∀ a ∈ listGo tag h k es, a.holds M (withCells σ tag τ)
  | [], _, _, _, _, _, hL => hL.elim
  | [e], _, h, τ₀, hes, _, hL => by
      refine ⟨τ₀, fun _ _ => rfl, ?_⟩
      intro a ha
      simp only [listGo, List.mem_cons, List.mem_nil_iff, or_false] at ha
      obtain ⟨h1, h2⟩ := hL
      rcases ha with rfl | rfl
      · show M.T _ _ ((e).eval M (withCells σ tag τ₀))
        rw [eval_withCells (hes e (by simp))]; exact h1
      · exact h2
  | e :: e' :: es, k, h, τ₀, hes, hh, hL => by
      obtain ⟨h1, c', h2, h3⟩ := hL
      let τ₁ : Nat → M.D := fun i => if i = k then c' else τ₀ i
      have hτ₁ : ∀ i, i < k → τ₁ i = τ₀ i := fun i hi => by
        simp only [τ₁, if_neg (show i ≠ k by omega)]
      obtain ⟨τ, hτ, hall⟩ := listGo_holds σ tag (e' :: es) (k + 1) (.var (.cell tag k)) τ₁
        (fun x hx => hes x (List.mem_cons_of_mem _ hx))
        (fun τ hτ => by
          show withCells σ tag τ (.cell tag k) = withCells σ tag τ₁ (.cell tag k)
          simp only [withCells, if_true]; exact hτ k (by omega))
        (by
          show ListSem M (withCells σ tag τ₁ (.cell tag k)) _
          simp only [withCells, if_true, τ₁]
          exact h3)
      have hτ₀ : ∀ i, i < k → τ i = τ₀ i := fun i hi => by rw [hτ i (by omega)]; exact hτ₁ i hi
      refine ⟨τ, hτ₀, ?_⟩
      intro a ha
      simp only [listGo, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · show M.T (h.eval M (withCells σ tag τ)) _ (e.eval M (withCells σ tag τ))
        rw [hh τ hτ₀, eval_withCells (hes e (by simp))]; exact h1
      · show M.T (h.eval M (withCells σ tag τ)) _ (withCells σ tag τ (.cell tag k))
        rw [hh τ hτ₀]
        simp only [withCells, if_true]
        rw [hτ k (by omega)]
        simp only [τ₁, if_true]
        exact h2
      · exact hall a ha

/-- `LIST[h, e1, ..., en]` for a head and elements that are not cell
variables. -/
theorem LIST_holds (σ : Var → M.D) (tag : String) (h : Term) (es : List Term)
    (hh : NoCell h) (hes : ∀ e ∈ es, NoCell e)
    (hL : ListSem M (h.eval M σ) (es.map (·.eval M σ))) :
    ∃ τ : Nat → M.D, ∀ a ∈ LIST tag h es, a.holds M (withCells σ tag τ) := by
  obtain ⟨τ, -, hall⟩ := listGo_holds σ tag es 2 h (fun _ => h.eval M σ) hes
    (fun τ _ => by rw [eval_withCells hh, eval_withCells hh])
    (by rw [eval_withCells hh]; exact hL)
  exact ⟨τ, hall⟩

theorem noCell_vi (s : String) (k : Nat) : NoCell (vi s k) := trivial
theorem noCell_v (s : String) : NoCell (v s) := trivial
theorem noCell_c (i : IRI) : NoCell (Rules.c i) := trivial

theorem noCell_idx (s : String) (n : Nat) : ∀ e ∈ idx s n, NoCell e := by
  intro e he
  simp only [idx, List.mem_map] at he
  obtain ⟨_, _, rfl⟩ := he
  trivial

theorem mem_idx {s : String} {n : Nat} {e : Term} :
    e ∈ idx s n ↔ ∃ k, k < n ∧ e = vi s (k + 1) := by
  simp only [idx, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- The indexed variables `?s_1 ... ?s_n` evaluate to the list they are sent
to. -/
theorem idx_eval (σ : Var → M.D) (s : String) (l : List M.D) (d : M.D)
    (hσ : ∀ k, σ (.i s (k + 1)) = l.getD k d) :
    (idx s l.length).map (·.eval M σ) = l := by
  apply List.ext_getElem
  · simp [idx]
  · intro k h1 h2
    simp only [idx, List.map_map, List.getElem_map, List.getElem_range, Function.comp_def]
    show σ (.i s (k + 1)) = _
    rw [hσ k]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## Table 4 -/

section T4
variable (h : Pinned.Rules.T4 M)
include h

theorem eqRef_s {s p o : M.D} (h1 : M.T s p o) : M.T s (cI M (.owl "sameAs")) s :=
  h.t4_r2 (fun | .v "s" => s | .v "p" => p | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩) (tr (v "s") sameAs (v "s")) (by simp)

theorem eqRef_p {s p o : M.D} (h1 : M.T s p o) : M.T p (cI M (.owl "sameAs")) p :=
  h.t4_r2 (fun | .v "s" => s | .v "p" => p | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩) (tr (v "p") sameAs (v "p")) (by simp)

theorem eqRef_o {s p o : M.D} (h1 : M.T s p o) : M.T o (cI M (.owl "sameAs")) o :=
  h.t4_r2 (fun | .v "s" => s | .v "p" => p | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩) (tr (v "o") sameAs (v "o")) (by simp)

theorem eqSym_ap {x y : M.D} (h1 : M.T x (cI M (.owl "sameAs")) y) :
    M.T y (cI M (.owl "sameAs")) x :=
  h.t4_r3 (fun | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩) _ (List.mem_singleton_self _)

theorem eqTrans_ap {x y z : M.D} (h1 : M.T x (cI M (.owl "sameAs")) y)
    (h2 : M.T y (cI M (.owl "sameAs")) z) : M.T x (cI M (.owl "sameAs")) z :=
  h.t4_r4 (fun | .v "x" => x | .v "y" => y | .v "z" => z | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem eqRepS_ap {s s' p o : M.D} (h1 : M.T s (cI M (.owl "sameAs")) s') (h2 : M.T s p o) :
    M.T s' p o :=
  h.t4_r5 (fun | .v "s" => s | .v "s'" => s' | .v "p" => p | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem eqRepO_ap {s p o o' : M.D} (h1 : M.T o (cI M (.owl "sameAs")) o') (h2 : M.T s p o) :
    M.T s p o' :=
  h.t4_r7 (fun | .v "s" => s | .v "o'" => o' | .v "p" => p | .v "o" => o | _ => s)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem eqDiff1_ap {x y : M.D} (h1 : M.T x (cI M (.owl "sameAs")) y)
    (h2 : M.T x (cI M (.owl "differentFrom")) y) : False :=
  h.t4_r8 (fun | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩)

theorem eqDiff2_ap {x y : M.D} {zs : List M.D} {i j : Nat} (hij : i < j) (hj : j < zs.length)
    (h1 : M.T x (cI M (.rdf "type")) (cI M (.owl "AllDifferent")))
    (h2 : M.T x (cI M (.owl "members")) y) (hL : ListSem M y zs)
    (h3 : M.T (zs[i]'(by omega)) (cI M (.owl "sameAs")) zs[j]) : False := by
  let σ : Var → M.D := fun
    | .v "x" => x | .v "y" => y | .i "z" (k + 1) => zs.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "y") (idx "z" zs.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "z" zs x (fun _ => rfl)]; exact hL)
  refine h.t4_r9 zs.length (i + 1) (j + 1) (by omega) (by omega) (by omega)
    (withCells σ "L" τ) ?_
  intro a ha
  simp only [eqDiff2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with (((rfl | rfl) | ha) | rfl)
  · exact h1
  · exact h2
  · exact hτ a ha
  · show M.T (zs.getD i x) _ (zs.getD j x)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < zs.length by omega),
      List.getElem?_eq_getElem hj, Option.getD_some]
    exact h3

end T4

/-! ## Table 5 -/

/-- The rules of Table 5 other than prp-key (`Pinned.Rules.T5` without
`t5_r19`), so that the term interpretation can be built from a model of a
rule set with prp-key replaced, such as `RLTheoryGuarded`. -/
structure T5K (M : Structure) : Prop where
  t5_r2 : ∀ ap ∈ builtinAnnotationProperties, (Rules.prpAp ap).Holds M
  t5_r3 : Rules.prpDom.Holds M
  t5_r4 : Rules.prpRng.Holds M
  t5_r5 : Rules.prpFp.Holds M
  t5_r6 : Rules.prpIfp.Holds M
  t5_r7 : Rules.prpIrp.Holds M
  t5_r8 : Rules.prpSymp.Holds M
  t5_r9 : Rules.prpAsyp.Holds M
  t5_r10 : Rules.prpTrp.Holds M
  t5_r11 : Rules.prpSpo1.Holds M
  t5_r12 : ∀ n, 1 ≤ n → (Rules.prpSpo2 n).Holds M
  t5_r13 : Rules.prpEqp1.Holds M
  t5_r14 : Rules.prpEqp2.Holds M
  t5_r15 : Rules.prpPdw.Holds M
  t5_r16 : ∀ n i j, 1 ≤ i → i < j → j ≤ n → (Rules.prpAdp n i j).Holds M
  t5_r17 : Rules.prpInv1.Holds M
  t5_r18 : Rules.prpInv2.Holds M
  t5_r20 : Rules.prpNpa1.Holds M
  t5_r21 : Rules.prpNpa2.Holds M

theorem T5K.of_T5 (h : Pinned.Rules.T5 M) : T5K M :=
  ⟨h.t5_r2, h.t5_r3, h.t5_r4, h.t5_r5, h.t5_r6, h.t5_r7, h.t5_r8, h.t5_r9, h.t5_r10, h.t5_r11,
   h.t5_r12, h.t5_r13, h.t5_r14, h.t5_r15, h.t5_r16, h.t5_r17, h.t5_r18, h.t5_r20, h.t5_r21⟩

section T5
variable (h : T5K M)
include h

theorem prpDom_ap {p c x y : M.D} (h1 : M.T p (cI M (.rdfs "domain")) c) (h2 : M.T x p y) :
    M.T x (cI M (.rdf "type")) c :=
  h.t5_r3 (fun | .v "p" => p | .v "c" => c | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpRng_ap {p c x y : M.D} (h1 : M.T p (cI M (.rdfs "range")) c) (h2 : M.T x p y) :
    M.T y (cI M (.rdf "type")) c :=
  h.t5_r4 (fun | .v "p" => p | .v "c" => c | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpFp_ap {p x y₁ y₂ : M.D} (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "FunctionalProperty")))
    (h2 : M.T x p y₁) (h3 : M.T x p y₂) : M.T y₁ (cI M (.owl "sameAs")) y₂ :=
  h.t5_r5 (fun | .v "p" => p | .v "x" => x | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem prpIfp_ap {p x₁ x₂ y : M.D}
    (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "InverseFunctionalProperty")))
    (h2 : M.T x₁ p y) (h3 : M.T x₂ p y) : M.T x₁ (cI M (.owl "sameAs")) x₂ :=
  h.t5_r6 (fun | .v "p" => p | .v "y" => y | .i "x" 1 => x₁ | .i "x" 2 => x₂ | _ => y)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem prpIrp_ap {p x : M.D}
    (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "IrreflexiveProperty"))) (h2 : M.T x p x) : False :=
  h.t5_r7 (fun | .v "p" => p | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩)

theorem prpSymp_ap {p x y : M.D}
    (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "SymmetricProperty"))) (h2 : M.T x p y) :
    M.T y p x :=
  h.t5_r8 (fun | .v "p" => p | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpAsyp_ap {p x y : M.D}
    (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "AsymmetricProperty"))) (h2 : M.T x p y)
    (h3 : M.T y p x) : False :=
  h.t5_r9 (fun | .v "p" => p | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩)

theorem prpTrp_ap {p x y z : M.D}
    (h1 : M.T p (cI M (.rdf "type")) (cI M (.owl "TransitiveProperty"))) (h2 : M.T x p y)
    (h3 : M.T y p z) : M.T x p z :=
  h.t5_r10 (fun | .v "p" => p | .v "x" => x | .v "y" => y | .v "z" => z | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem prpSpo1_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.rdfs "subPropertyOf")) p₂)
    (h2 : M.T x p₁ y) : M.T x p₂ y :=
  h.t5_r11 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpEqp1_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.owl "equivalentProperty")) p₂)
    (h2 : M.T x p₁ y) : M.T x p₂ y :=
  h.t5_r13 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpEqp2_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.owl "equivalentProperty")) p₂)
    (h2 : M.T x p₂ y) : M.T x p₁ y :=
  h.t5_r14 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpPdw_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.owl "propertyDisjointWith")) p₂)
    (h2 : M.T x p₁ y) (h3 : M.T x p₂ y) : False :=
  h.t5_r15 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩)

theorem prpInv1_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.owl "inverseOf")) p₂)
    (h2 : M.T x p₁ y) : M.T y p₂ x :=
  h.t5_r17 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpInv2_ap {p₁ p₂ x y : M.D} (h1 : M.T p₁ (cI M (.owl "inverseOf")) p₂)
    (h2 : M.T x p₂ y) : M.T y p₁ x :=
  h.t5_r18 (fun | .i "p" 1 => p₁ | .i "p" 2 => p₂ | .v "x" => x | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem prpNpa1_ap {x i₁ i₂ p : M.D} (h1 : M.T x (cI M (.owl "sourceIndividual")) i₁)
    (h2 : M.T x (cI M (.owl "assertionProperty")) p)
    (h3 : M.T x (cI M (.owl "targetIndividual")) i₂) (h4 : M.T i₁ p i₂) : False :=
  h.t5_r20 (fun | .v "x" => x | .i "i" 1 => i₁ | .i "i" 2 => i₂ | .v "p" => p | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => nomatch h⟩⟩⟩⟩)

theorem prpNpa2_ap {x i lt p : M.D} (h1 : M.T x (cI M (.owl "sourceIndividual")) i)
    (h2 : M.T x (cI M (.owl "assertionProperty")) p)
    (h3 : M.T x (cI M (.owl "targetValue")) lt) (h4 : M.T i p lt) : False :=
  h.t5_r21 (fun | .v "x" => x | .v "i" => i | .v "lt" => lt | .v "p" => p | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => nomatch h⟩⟩⟩⟩)

theorem prpAdp_ap {x y u w : M.D} {ps : List M.D} {i j : Nat} (hij : i < j) (hj : j < ps.length)
    (h1 : M.T x (cI M (.rdf "type")) (cI M (.owl "AllDisjointProperties")))
    (h2 : M.T x (cI M (.owl "members")) y) (hL : ListSem M y ps)
    (h3 : M.T u (ps[i]'(by omega)) w) (h4 : M.T u ps[j] w) : False := by
  let σ : Var → M.D := fun
    | .v "x" => x | .v "y" => y | .v "u" => u | .v "v" => w | .i "p" (k + 1) => ps.getD k x
    | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "y") (idx "p" ps.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "p" ps x (fun _ => rfl)]; exact hL)
  have hi' : ps.getD i x = ps[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ps.length by omega)]
  have hj' : ps.getD j x = ps[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  refine h.t5_r16 ps.length (i + 1) (j + 1) (by omega) (by omega) (by omega)
    (withCells σ "L" τ) ?_
  intro a ha
  simp only [prpAdp, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with (((rfl | rfl) | ha) | rfl | rfl)
  · exact h1
  · exact h2
  · exact hτ a ha
  · show M.T u (ps.getD i x) w
    rw [hi']; exact h3
  · show M.T u (ps.getD j x) w
    rw [hj']; exact h4

/-- prp-spo2: a chain `us[0] ps[0] us[1] ... ps[n-1] us[n]`. -/
theorem prpSpo2_ap {p x : M.D} {ps us : List M.D} (hlen : us.length = ps.length + 1)
    (h1 : M.T p (cI M (.owl "propertyChainAxiom")) x) (hL : ListSem M x ps)
    (hch : ∀ k (hk : k < ps.length), M.T (us[k]'(by omega)) ps[k] (us[k + 1]'(by omega))) :
    M.T (us[0]'(by omega)) p (us[ps.length]'(by omega)) := by
  have hne := hL.ne_nil
  let σ : Var → M.D := fun
    | .v "p" => p | .v "x" => x | .i "p" (k + 1) => ps.getD k x | .i "u" (k + 1) => us.getD k x
    | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "x") (idx "p" ps.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "p" ps x (fun _ => rfl)]; exact hL)
  have hge : 1 ≤ ps.length := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have := h.t5_r12 ps.length hge (withCells σ "L" τ) (by
    intro a ha
    simp only [prpSpo2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map, List.mem_range] at ha
    rcases ha with ((rfl | ha) | ⟨k, hk, rfl⟩)
    · exact h1
    · exact hτ a ha
    · show M.T (us.getD k x) (ps.getD k x) (us.getD (k + 1) x)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (show k < us.length by omega),
        List.getElem?_eq_getElem (show k + 1 < us.length by omega), Option.getD_some]
      exact hch k hk) _ (List.mem_singleton_self _)
  have e1 : us.getD 0 x = us[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < us.length by omega)]
  have e2 : us.getD ps.length x = us[ps.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show ps.length < us.length by omega)]
  change M.T (us.getD 0 x) p (us.getD ps.length x) at this
  rwa [e1, e2] at this

end T5

/-- prp-key, for key values `zs` shared by `x` and `y`. -/
theorem prpKey_ap (h19 : ∀ n, 1 ≤ n → (Rules.prpKey n).Holds M) {c u x y : M.D} {ps zs : List M.D} (hlen : zs.length = ps.length)
    (h1 : M.T c (cI M (.owl "hasKey")) u) (hL : ListSem M u ps)
    (hx : M.T x (cI M (.rdf "type")) c) (hy : M.T y (cI M (.rdf "type")) c)
    (hkey : ∀ k (hk : k < ps.length), M.T x ps[k] (zs[k]'(by omega)) ∧ M.T y ps[k] (zs[k]'(by omega))) :
    M.T x (cI M (.owl "sameAs")) y := by
  have hne := hL.ne_nil
  let σ : Var → M.D := fun
    | .v "c" => c | .v "u" => u | .v "x" => x | .v "y" => y
    | .i "p" (k + 1) => ps.getD k x | .i "z" (k + 1) => zs.getD k x
    | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "u") (idx "p" ps.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "p" ps x (fun _ => rfl)]; exact hL)
  have hge : 1 ≤ ps.length := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hget : ∀ k (hk : k < ps.length), ps.getD k x = ps[k] ∧ zs.getD k x = zs[k]'(by omega) :=
    fun k hk => ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk],
      by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < zs.length by omega)]⟩
  exact h19 ps.length hge (withCells σ "L" τ) (by
    intro a ha
    simp only [prpKey, keyAtoms, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.cons_append, List.nil_append, List.append_assoc] at ha
    rcases ha with rfl | ha | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩
    · exact h1
    · exact hτ a ha
    · exact hx
    · show M.T x (ps.getD k x) (zs.getD k x)
      rw [(hget k hk).1, (hget k hk).2]; exact (hkey k hk).1
    · exact hy
    · show M.T y (ps.getD k x) (zs.getD k x)
      rw [(hget k hk).1, (hget k hk).2]; exact (hkey k hk).2) _ (List.mem_singleton_self _)


/-! ## Table 6 -/

section T6
variable (h : Pinned.Rules.T6 M)
include h

theorem clsThing_ap : M.T (cI M V.owlThing) (cI M (.rdf "type")) (cI M (.owl "Class")) :=
  h.t6_r2 (fun _ => cI M V.owlThing) (fun _ h => nomatch h) _ (List.mem_singleton_self _)

theorem clsNothing1_ap : M.T (cI M V.owlNothing) (cI M (.rdf "type")) (cI M (.owl "Class")) :=
  h.t6_r3 (fun _ => cI M V.owlNothing) (fun _ h => nomatch h) _ (List.mem_singleton_self _)

theorem clsNothing2_ap {x : M.D} (h1 : M.T x (cI M (.rdf "type")) (cI M V.owlNothing)) : False :=
  h.t6_r4 (fun _ => x) (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩)

theorem clsInt1_ap {c x y : M.D} {cs : List M.D} (h1 : M.T c (cI M (.owl "intersectionOf")) x)
    (hL : ListSem M x cs) (hy : ∀ ck ∈ cs, M.T y (cI M (.rdf "type")) ck) :
    M.T y (cI M (.rdf "type")) c := by
  have hne := hL.ne_nil
  let σ : Var → M.D := fun
    | .v "c" => c | .v "x" => x | .v "y" => y | .i "c" (k + 1) => cs.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "x") (idx "c" cs.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "c" cs x (fun _ => rfl)]; exact hL)
  have hge : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  exact h.t6_r5 cs.length hge (withCells σ "L" τ) (by
    intro a ha
    simp only [clsInt1, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map, mem_idx] at ha
    rcases ha with ((rfl | ha) | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
    · exact h1
    · exact hτ a ha
    · show M.T y (cI M (.rdf "type")) (cs.getD k x)
      exact hy _ (by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk)) _ (List.mem_singleton_self _)

theorem clsInt2_ap {c x y : M.D} {cs : List M.D} (h1 : M.T c (cI M (.owl "intersectionOf")) x)
    (hL : ListSem M x cs) (hy : M.T y (cI M (.rdf "type")) c) :
    ∀ ck ∈ cs, M.T y (cI M (.rdf "type")) ck := by
  have hne := hL.ne_nil
  let σ : Var → M.D := fun
    | .v "c" => c | .v "x" => x | .v "y" => y | .i "c" (k + 1) => cs.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "x") (idx "c" cs.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "c" cs x (fun _ => rfl)]; exact hL)
  have hge : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hh := h.t6_r6 cs.length hge (withCells σ "L" τ) (by
    intro a ha
    simp only [clsInt2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with ((rfl | ha) | rfl)
    · exact h1
    · exact hτ a ha
    · exact hy)
  intro ck hck
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hck
  have := hh (tr (v "y") rdfType (vi "c" (k + 1))) (by
    simp only [List.mem_map, mem_idx]
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
  change M.T y (cI M (.rdf "type")) (cs.getD k x) at this
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this

theorem clsUni_ap {c x y : M.D} {cs : List M.D} {i : Nat} (hi : i < cs.length)
    (h1 : M.T c (cI M (.owl "unionOf")) x) (hL : ListSem M x cs)
    (hy : M.T y (cI M (.rdf "type")) cs[i]) : M.T y (cI M (.rdf "type")) c := by
  let σ : Var → M.D := fun
    | .v "c" => c | .v "x" => x | .v "y" => y | .i "c" (k + 1) => cs.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "x") (idx "c" cs.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "c" cs x (fun _ => rfl)]; exact hL)
  exact h.t6_r7 cs.length (i + 1) (by omega) (by omega) (withCells σ "L" τ) (by
    intro a ha
    simp only [clsUni, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with ((rfl | ha) | rfl)
    · exact h1
    · exact hτ a ha
    · show M.T y (cI M (.rdf "type")) (cs.getD i x)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hy) _
    (List.mem_singleton_self _)

theorem clsCom_ap {c₁ c₂ x : M.D} (h1 : M.T c₁ (cI M (.owl "complementOf")) c₂)
    (h2 : M.T x (cI M (.rdf "type")) c₁) (h3 : M.T x (cI M (.rdf "type")) c₂) : False :=
  h.t6_r8 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩)

theorem clsSvf1_ap {x y p u w : M.D} (h1 : M.T x (cI M (.owl "someValuesFrom")) y)
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u p w)
    (h4 : M.T w (cI M (.rdf "type")) y) : M.T u (cI M (.rdf "type")) x :=
  h.t6_r9 (fun | .v "x" => x | .v "y" => y | .v "p" => p | .v "u" => u | .v "v" => w | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => nomatch h⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem clsSvf2_ap {x p u w : M.D} (h1 : M.T x (cI M (.owl "someValuesFrom")) (cI M V.owlThing))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u p w) : M.T u (cI M (.rdf "type")) x :=
  h.t6_r10 (fun | .v "x" => x | .v "p" => p | .v "u" => u | .v "v" => w | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem clsAvf_ap {x y p u w : M.D} (h1 : M.T x (cI M (.owl "allValuesFrom")) y)
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u (cI M (.rdf "type")) x)
    (h4 : M.T u p w) : M.T w (cI M (.rdf "type")) y :=
  h.t6_r11 (fun | .v "x" => x | .v "y" => y | .v "p" => p | .v "u" => u | .v "v" => w | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => nomatch h⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem clsHv1_ap {x y p u : M.D} (h1 : M.T x (cI M (.owl "hasValue")) y)
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u (cI M (.rdf "type")) x) : M.T u p y :=
  h.t6_r12 (fun | .v "x" => x | .v "y" => y | .v "p" => p | .v "u" => u | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem clsHv2_ap {x y p u : M.D} (h1 : M.T x (cI M (.owl "hasValue")) y)
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u p y) : M.T u (cI M (.rdf "type")) x :=
  h.t6_r13 (fun | .v "x" => x | .v "y" => y | .v "p" => p | .v "u" => u | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩) _ (List.mem_singleton_self _)

theorem clsMaxc1_ap {x p u y : M.D} (h1 : M.T x (cI M (.owl "maxCardinality")) (M.const (nnInt 0)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u (cI M (.rdf "type")) x)
    (h4 : M.T u p y) : False :=
  h.t6_r14 (fun | .v "x" => x | .v "p" => p | .v "u" => u | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => nomatch h⟩⟩⟩⟩)

theorem clsMaxc2_ap {x p u y₁ y₂ : M.D}
    (h1 : M.T x (cI M (.owl "maxCardinality")) (M.const (nnInt 1)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T u (cI M (.rdf "type")) x)
    (h4 : M.T u p y₁) (h5 : M.T u p y₂) : M.T y₁ (cI M (.owl "sameAs")) y₂ :=
  h.t6_r15 (fun | .v "x" => x | .v "p" => p | .v "u" => u | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem clsMaxqc1_ap {x p c u y : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 0)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onClass")) c)
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y) (h6 : M.T y (cI M (.rdf "type")) c) :
    False :=
  h.t6_r16 (fun | .v "x" => x | .v "p" => p | .v "c" => c | .v "u" => u | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5,
        List.forall_mem_cons.2 ⟨h6, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)

theorem clsMaxqc2_ap {x p u y : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 0)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onClass")) (cI M V.owlThing))
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y) : False :=
  h.t6_r17 (fun | .v "x" => x | .v "p" => p | .v "u" => u | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, fun _ h => nomatch h⟩⟩⟩⟩⟩)

theorem clsMaxqc3_ap {x p c u y₁ y₂ : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 1)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onClass")) c)
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y₁) (h6 : M.T y₁ (cI M (.rdf "type")) c)
    (h7 : M.T u p y₂) (h8 : M.T y₂ (cI M (.rdf "type")) c) : M.T y₁ (cI M (.owl "sameAs")) y₂ :=
  h.t6_r18 (fun | .v "x" => x | .v "p" => p | .v "c" => c | .v "u" => u | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6,
        List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem clsMaxqc4_ap {x p u y₁ y₂ : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 1)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onClass")) (cI M V.owlThing))
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y₁) (h6 : M.T u p y₂) :
    M.T y₁ (cI M (.owl "sameAs")) y₂ :=
  h.t6_r19 (fun | .v "x" => x | .v "p" => p | .v "u" => u | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5,
        List.forall_mem_cons.2 ⟨h6, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

theorem clsOo_ap {c x : M.D} {ys : List M.D} (h1 : M.T c (cI M (.owl "oneOf")) x)
    (hL : ListSem M x ys) : ∀ y ∈ ys, M.T y (cI M (.rdf "type")) c := by
  have hne := hL.ne_nil
  let σ : Var → M.D := fun
    | .v "c" => c | .v "x" => x | .i "y" (k + 1) => ys.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "x") (idx "y" ys.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "y" ys x (fun _ => rfl)]; exact hL)
  have hge : 1 ≤ ys.length := by
    cases ys with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hh := h.t6_r20 ys.length hge (withCells σ "L" τ) (by
    intro a ha
    simp only [clsOo, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with (rfl | ha)
    · exact h1
    · exact hτ a ha)
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have := hh (tr (vi "y" (k + 1)) rdfType (v "c")) (by
    simp only [List.mem_map, mem_idx]
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
  change M.T (ys.getD k x) (cI M (.rdf "type")) c at this
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this

end T6

/-! ## Table 7 -/

section T7
variable (h : Pinned.Rules.T7 M)
include h

theorem caxSco_ap {c₁ c₂ x : M.D} (h1 : M.T c₁ (cI M (.rdfs "subClassOf")) c₂)
    (h2 : M.T x (cI M (.rdf "type")) c₁) : M.T x (cI M (.rdf "type")) c₂ :=
  h.t7_r2 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem caxEqc1_ap {c₁ c₂ x : M.D} (h1 : M.T c₁ (cI M (.owl "equivalentClass")) c₂)
    (h2 : M.T x (cI M (.rdf "type")) c₁) : M.T x (cI M (.rdf "type")) c₂ :=
  h.t7_r3 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem caxEqc2_ap {c₁ c₂ x : M.D} (h1 : M.T c₁ (cI M (.owl "equivalentClass")) c₂)
    (h2 : M.T x (cI M (.rdf "type")) c₂) : M.T x (cI M (.rdf "type")) c₁ :=
  h.t7_r4 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, fun _ h => nomatch h⟩⟩) _
    (List.mem_singleton_self _)

theorem caxDw_ap {c₁ c₂ x : M.D} (h1 : M.T c₁ (cI M (.owl "disjointWith")) c₂)
    (h2 : M.T x (cI M (.rdf "type")) c₁) (h3 : M.T x (cI M (.rdf "type")) c₂) : False :=
  h.t7_r5 (fun | .i "c" 1 => c₁ | .i "c" 2 => c₂ | .v "x" => x | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
      List.forall_mem_cons.2 ⟨h3, fun _ h => nomatch h⟩⟩⟩)

theorem caxAdc_ap {x y z : M.D} {cs : List M.D} {i j : Nat} (hij : i < j) (hj : j < cs.length)
    (h1 : M.T x (cI M (.rdf "type")) (cI M (.owl "AllDisjointClasses")))
    (h2 : M.T x (cI M (.owl "members")) y) (hL : ListSem M y cs)
    (h3 : M.T z (cI M (.rdf "type")) (cs[i]'(by omega))) (h4 : M.T z (cI M (.rdf "type")) cs[j]) :
    False := by
  let σ : Var → M.D := fun
    | .v "x" => x | .v "y" => y | .v "z" => z | .i "c" (k + 1) => cs.getD k x | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (v "y") (idx "c" cs.length) trivial (noCell_idx _ _)
    (by rw [idx_eval σ "c" cs x (fun _ => rfl)]; exact hL)
  refine h.t7_r6 cs.length (i + 1) (j + 1) (by omega) (by omega) (by omega)
    (withCells σ "L" τ) ?_
  intro a ha
  simp only [caxAdc, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with (((rfl | rfl) | ha) | rfl | rfl)
  · exact h1
  · exact h2
  · exact hτ a ha
  · show M.T z (cI M (.rdf "type")) (cs.getD i x)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < cs.length by omega)]
      using h3
  · show M.T z (cI M (.rdf "type")) (cs.getD j x)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h4

end T7

/-! ## Table 8 -/

section T8
variable {D : DatatypeMap} (h : Pinned.Rules.T8 D M)
include h

theorem dtType2_ap {lt : Literal} {dt : IRI} {v : D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hs : D.InValueSpace dt v) :
    M.T (M.const (.lit lt)) (cI M (.rdf "type")) (cI M dt) :=
  h.t8_r3 lt dt v hdt hv hs (fun _ => cI M dt) (fun _ h => nomatch h) _ (List.mem_singleton_self _)

theorem dtEq_ap {lt₁ lt₂ : Literal} {v : D.Val} (h₁ : D.value lt₁ = some v)
    (h₂ : D.value lt₂ = some v) :
    M.T (M.const (.lit lt₁)) (cI M (.owl "sameAs")) (M.const (.lit lt₂)) :=
  h.t8_r4 lt₁ lt₂ v h₁ h₂ (fun _ => M.const (.lit lt₁)) (fun _ h => nomatch h) _
    (List.mem_singleton_self _)

theorem dtDiff_ap {lt₁ lt₂ : Literal} {v₁ v₂ : D.Val} (h₁ : D.value lt₁ = some v₁)
    (h₂ : D.value lt₂ = some v₂) (hne : v₁ ≠ v₂) :
    M.T (M.const (.lit lt₁)) (cI M (.owl "differentFrom")) (M.const (.lit lt₂)) :=
  h.t8_r5 lt₁ lt₂ v₁ v₂ h₁ h₂ hne (fun _ => M.const (.lit lt₁)) (fun _ h => nomatch h) _
    (List.mem_singleton_self _)

theorem dtNotType_ap {lt : Literal} {dt : IRI} {v : D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hn : D.NotInValueSpace dt v)
    (h1 : M.T (M.const (.lit lt)) (cI M (.rdf "type")) (cI M dt)) : False :=
  h.t8_r6 lt dt v hdt hv hn (fun _ => cI M dt) (List.forall_mem_cons.2 ⟨h1, fun _ h => nomatch h⟩)

end T8

end Complete
end Full
end OwlRlPr1
