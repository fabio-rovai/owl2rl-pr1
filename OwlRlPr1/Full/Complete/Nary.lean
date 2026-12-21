import OwlRlPr1.Full.Complete.ClassExpr

/-!
# Helpers for the n-ary axioms

The RDF encodings of n-ary axioms: consecutive pairs (`chainPairs`, for
EquivalentClasses, EquivalentObjectProperties, EquivalentDataProperties and
SameIndividual) and the two-or-more split of `disjointRDF` (DisjointClasses,
DisjointObjectProperties, DisjointDataProperties, DifferentIndividuals).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

theorem Zip2.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Zip2 R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Zip2.length_eq h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Zip2.get {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Zip2 R as bs →
      ∀ (i : Nat) (h₁ : i < as.length) (h₂ : i < bs.length), R as[i] bs[i]
  | [], [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, ⟨h, _⟩, 0, _, _ => h
  | _ :: _, _ :: _, ⟨_, h⟩, i + 1, h₁, h₂ => by
    simp only [List.getElem_cons_succ]
    exact Zip2.get h i (by simpa using h₁) (by simpa using h₂)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem mapIdx_ce (q : List Nat) :
    ∀ (j : Nat) (CEs : List ClassExpr), mapIdx ClassExpr.toRDF q j CEs = ClassExpr.toRDFL q j CEs
  | _, [] => rfl
  | j, CE :: CEs => by simp [mapIdx, ClassExpr.toRDFL, mapIdx_ce q (j + 1) CEs]

theorem mapIdx_length {α : Type} (f : List Nat → α → Node × Graph) (q : List Nat) :
    ∀ (j : Nat) (l : List α), (mapIdx f q j l).length = l.length
  | _, [] => rfl
  | j, _ :: l => by simp [mapIdx, mapIdx_length f q (j + 1) l]

theorem mapIdx_getElem {α : Type} (f : List Nat → α → Node × Graph) (q : List Nat) :
    ∀ (j : Nat) (l : List α) (i : Nat) (h : i < (mapIdx f q j l).length),
      (mapIdx f q j l)[i] = f ((j + i) :: q) (l[i]'(by rw [mapIdx_length] at h; exact h))
  | _, [], _, h => by simp [mapIdx] at h
  | j, a :: l, 0, _ => by simp [mapIdx]
  | j, a :: l, i + 1, h => by
    simp only [mapIdx, List.getElem_cons_succ]
    rw [mapIdx_getElem f q (j + 1) l i]
    simp [Nat.add_assoc, Nat.add_comm 1 i]

theorem chainPairs_mem (p : Node) :
    ∀ (l : List Node) (i : Nat) (h : i + 1 < l.length), ⟨l[i], p, l[i + 1]⟩ ∈ chainPairs p l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: rest, 0, _ => by simp [chainPairs]
  | x :: y :: rest, i + 1, h => by
    simp only [chainPairs, List.getElem_cons_succ]
    exact List.mem_cons_of_mem _ (chainPairs_mem p (y :: rest) i (by simpa using h))

/-- A relation that holds of consecutive elements holds of all pairs, if it
is an equivalence. -/
theorem chain_all_pairs {α : Type} (S : α → α → Prop) (hr : ∀ a, S a a)
    (hs : ∀ a b, S a b → S b a) (ht : ∀ a b c, S a b → S b c → S a c) (l : List α)
    (h : ∀ i (hi : i + 1 < l.length), S l[i] l[i + 1]) :
    ∀ j k (hj : j < l.length) (hk : k < l.length), S l[j] l[k] := by
  have fwd : ∀ d j (hd : j + d < l.length), S (l[j]'(by omega)) l[j + d] := by
    intro d
    induction d with
    | zero => intro j hd; exact hr _
    | succ d ih =>
      intro j hd
      exact ht _ _ _ (ih j (by omega)) (h (j + d) (by omega))
  intro j k hj hk
  rcases Nat.le_total j k with hjk | hjk
  · have := fwd (k - j) j (by omega)
    simp only [show j + (k - j) = k by omega] at this
    exact this
  · have := fwd (j - k) k (by omega)
    simp only [show k + (j - k) = j by omega] at this
    exact hs _ _ this

theorem allPairs_of {α : Type} {l : List α} {R : α → α → Prop}
    (h : ∀ j k (hj : j < l.length) (hk : k < l.length), R l[j] l[k]) : Interp.AllPairs l R := by
  intro j k a b ha hb
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact h j k hj hk

theorem distinctPairs_of {α : Type} {l : List α} {R : α → α → Prop}
    (h : ∀ j k (hj : j < l.length) (hk : k < l.length), j < k → R l[j] l[k] ∧ R l[k] l[j]) :
    Interp.DistinctPairs l R := by
  intro j k a b hne ha hb
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (h j k hj hk hlt).1
  · exact (h k j hk hj hlt).2

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- The two encodings of an n-ary disjointness axiom. -/
theorem disjoint_cases {k : Nat} {p c : Node} {es : List (Node × Graph)} (hlen : 2 ≤ es.length)
    (hG : K.Holds ((disjointRDF k p c es).mains ++ (disjointRDF k p c es).side)) :
    (∀ e ∈ es, K.Holds e.2) ∧
    ((∃ h : es.length = 2, K.T (es[0]'(by omega)).1 p (es[1]'(by omega)).1) ∨
     (2 < es.length ∧ ∃ x y : Node, K.T x R.rdfType c ∧ K.T x (R.owl "members") y ∧
      ListSem K.M (K.val y) (es.map fun e => K.val e.1))) := by
  match es, hlen with
  | [e₁, e₂], _ =>
    simp only [disjointRDF] at hG
    rw [K.holds_append, K.holds_cons, K.holds_append] at hG
    refine ⟨?_, Or.inl ⟨rfl, hG.1.1⟩⟩
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hG.2.1
    · exact hG.2.2
  | e₁ :: e₂ :: e₃ :: rest, _ =>
    simp only [disjointRDF] at hG
    rw [K.holds_append, K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, ht, hm, hs⟩ := hG
    exact ⟨(K.seq_holds _ 0 _ hs).1, Or.inr ⟨by simp, _, _, ht, hm,
      K.listSem_of (List.cons_ne_nil _ _) hs⟩⟩

/-- Every element of a `LIST` is the object of an `rdf:first` triple. -/
theorem listSem_first {c : K.M.D} :
    ∀ {es : List K.M.D}, ListSem K.M c es → ∀ e ∈ es, ∃ c', K.M.T c' (cI K.M (.rdf "first")) e
  | [], h, _, _ => h.elim
  | [_], h, e, he => by
    simp only [List.mem_singleton] at he
    subst he; exact ⟨c, h.1⟩
  | _ :: _ :: _, ⟨h1, c', _, h3⟩, e, he => by
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨c, h1⟩
    · exact listSem_first h3 e (by simpa using he)

end Ctx

end Complete
end Full
end OwlRlPr1
