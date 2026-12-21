import OwlRlPr1.Full.Complete.Interp

/-!
# Class expressions in the term interpretation

The two structural lemmas over the OWL 2 RL grammar (Profiles §4.2.3), for
a class expression `CE` whose triples `T(CE)` hold in a model `M` of the
rules:

* `ce_sub`: for a subClassExpression, `x ∈ (CE)C` in J implies
  `T(x, rdf:type, T(CE))` in `M` (cls-int1, cls-uni, cls-oo, cls-svf1,
  cls-svf2, cls-hv2, dt-type2);
* `ce_super`: for a superClassExpression without a qualified data maximum
  cardinality, `T(x, rdf:type, T(CE))` in `M` implies `x ∈ (CE)C` in J
  (cls-nothing2, cls-int2, cls-com, cls-avf, cls-hv1, cls-maxc1, cls-maxc2,
  cls-maxqc1 to cls-maxqc4, dt-not-type, and dt-diff with eq-diff1 for data
  values).

`dr_sub` and `dr_super` are the same for OWL 2 RL data ranges.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

/-- Two lists related pointwise. -/
def Zip2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Zip2 R as bs
  | _, _ => False

theorem Zip2.all {α β : Type} {R : α → β → Prop} {A : α → Prop} {B : β → Prop}
    (hR : ∀ a b, R a b → A a → B b) :
    ∀ {as : List α} {bs : List β}, Zip2 R as bs → (∀ a ∈ as, A a) → ∀ b ∈ bs, B b
  | [], [], _, _ => fun _ h => nomatch h
  | a :: as, b :: bs, ⟨h1, h2⟩, hA => by
    intro b' hb'
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact hR a b' h1 (hA a (by simp))
    · exact Zip2.all hR h2 (fun a' ha' => hA a' (by simp [ha'])) b' hb'
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem Zip2.all_rev {α β : Type} {R : α → β → Prop} {A : α → Prop} {B : β → Prop}
    (hR : ∀ a b, R a b → B b → A a) :
    ∀ {as : List α} {bs : List β}, Zip2 R as bs → (∀ b ∈ bs, B b) → ∀ a ∈ as, A a
  | [], [], _, _ => fun _ h => nomatch h
  | a :: as, b :: bs, ⟨h1, h2⟩, hB => by
    intro a' ha'
    simp only [List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · exact hR a' b h1 (hB b (by simp))
    · exact Zip2.all_rev hR h2 (fun b' hb' => hB b' (by simp [hb'])) a' ha'
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem Zip2.any {α β : Type} {R : α → β → Prop} {A : α → Prop} {B : β → Prop}
    (hR : ∀ a b, R a b → A a → B b) :
    ∀ {as : List α} {bs : List β}, Zip2 R as bs → (∃ a ∈ as, A a) → ∃ b ∈ bs, B b
  | [], [], _, ⟨_, h, _⟩ => nomatch h
  | a :: as, b :: bs, ⟨h1, h2⟩, ⟨a', ha', hA⟩ => by
    simp only [List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · exact ⟨b, by simp, hR a' b h1 hA⟩
    · obtain ⟨b', hb', hB⟩ := Zip2.any hR h2 ⟨a', ha', hA⟩
      exact ⟨b', by simp [hb'], hB⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem atMost_zero {α : Type} {P : α → Prop} (h : ∀ a, ¬ P a) : AtMost 0 P := by
  intro l _ hl
  cases l with
  | nil => exact Nat.le_refl _
  | cons a _ => exact absurd (hl a (by simp)) (h a)

theorem atMost_one {α : Type} {P : α → Prop} (h : ∀ a b, P a → P b → a = b) : AtMost 1 P := by
  intro l hnd hl
  match l, hnd, hl with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | a :: b :: _, hnd, hl =>
    have hab := h a b (hl a (by simp)) (hl b (by simp))
    subst hab
    simp at hnd

mutual
theorem DataRange.arity_of_isRL : ∀ (DR : DataRange), DR.isRL = true → DR.arity = 1
  | .datatype _, _ => rfl
  | .intersectionOf [], _ => rfl
  | .intersectionOf (DR :: DRs), h => by
    simp only [DataRange.isRL, DataRange.isRLAll, Bool.and_eq_true] at h
    exact DataRange.arity_of_isRL DR h.1
  | .unionOf _, h => by simp [DataRange.isRL] at h
  | .complementOf _, h => by simp [DataRange.isRL] at h
  | .oneOf _, h => by simp [DataRange.isRL] at h
  | .datatypeRestriction _ _, h => by simp [DataRange.isRL] at h
end

/-- Data property lists of RL data restrictions have one property. -/
theorem single_of_wf {Ps : List IRI} {DR : DataRange} (hrl : DR.isRL = true)
    (hwf : (decide (1 ≤ Ps.length) && Ps.length == DR.arity && DR.wf) = true) :
    ∃ P, Ps = [P] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  rw [DataRange.arity_of_isRL DR hrl] at hwf
  match Ps, hwf with
  | [P], _ => exact ⟨P, rfl⟩

section DataRules
variable {M : Structure}

/-- cls-maxdqc1 of `Full/Statement.lean`, the rule the second variant of
repair (b) adds for `DataMaxCardinality( 0 DPE DR )`. -/
theorem clsMaxdqc1_ap (h : Rules.clsMaxdqc1.Holds M) {x p d u y : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 0)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onDataRange")) d)
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y) (h6 : M.T y (cI M (.rdf "type")) d) :
    False :=
  h (fun | .v "x" => x | .v "p" => p | .v "d" => d | .v "u" => u | .v "y" => y | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5,
        List.forall_mem_cons.2 ⟨h6, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩)

/-- cls-maxdqc2, for `DataMaxCardinality( 1 DPE DR )`. -/
theorem clsMaxdqc2_ap (h : Rules.clsMaxdqc2.Holds M) {x p d u y₁ y₂ : M.D}
    (h1 : M.T x (cI M (.owl "maxQualifiedCardinality")) (M.const (nnInt 1)))
    (h2 : M.T x (cI M (.owl "onProperty")) p) (h3 : M.T x (cI M (.owl "onDataRange")) d)
    (h4 : M.T u (cI M (.rdf "type")) x) (h5 : M.T u p y₁) (h6 : M.T y₁ (cI M (.rdf "type")) d)
    (h7 : M.T u p y₂) (h8 : M.T y₂ (cI M (.rdf "type")) d) : M.T y₁ (cI M (.owl "sameAs")) y₂ :=
  h (fun | .v "x" => x | .v "p" => p | .v "d" => d | .v "u" => u | .i "y" 1 => y₁ | .i "y" 2 => y₂ | _ => x)
    (List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3,
      List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6,
        List.forall_mem_cons.2 ⟨h7, List.forall_mem_cons.2 ⟨h8, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩) _
    (List.mem_singleton_self _)

end DataRules

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- The vocabulary and literals of a class expression are good. -/
def GoodCE (CE : ClassExpr) : Prop :=
  (∀ u ∈ CE.uses, K.GoodUse u) ∧ ∀ lt ∈ CE.lits, (D.value lt).isSome = true ∧ K.L lt

def GoodCEL (CEs : List ClassExpr) : Prop :=
  (∀ u ∈ ClassExpr.usesL CEs, K.GoodUse u) ∧
    ∀ lt ∈ ClassExpr.litsL CEs, (D.value lt).isSome = true ∧ K.L lt

/-- `M` satisfies cls-maxdqc1 and cls-maxdqc2. -/
def DataRules : Prop := Rules.clsMaxdqc1.Holds K.M ∧ Rules.clsMaxdqc2.Holds K.M

/-- A class expression has no qualified data maximum cardinality (repair (b),
first variant), or `M` satisfies the two rules for it (second variant). -/
def QD (b : Bool) : Prop := b = false ∨ K.DataRules

theorem qd_left {a b : Bool} (h : K.QD (a || b)) : K.QD a :=
  h.imp (fun h => (Bool.or_eq_false_iff.1 h).1) id

theorem qd_right {a b : Bool} (h : K.QD (a || b)) : K.QD b :=
  h.imp (fun h => (Bool.or_eq_false_iff.1 h).2) id

/-- The restriction triples. -/
theorem holds_restriction {x : Node} {prop : Node × Graph} {rest : Graph}
    (h : K.Holds (restriction x prop rest).2) :
    K.T x (R.owl "onProperty") prop.1 ∧ K.Holds prop.2 ∧ K.Holds rest := by
  simp only [restriction] at h
  rw [K.holds_append, K.holds_cons, K.holds_cons] at h
  exact ⟨h.1.2.1, h.1.2.2, h.2⟩

/-- A list of triples' main nodes, as a `LIST` in `M`. -/
theorem listSem_of {q : List Nat} {els : List (Node × Graph)} (hne : els ≠ [])
    (h : K.Holds (seqRDF q 0 els).2) :
    ListSem K.M (K.val (seqRDF q 0 els).1) (els.map fun e => K.val e.1) :=
  (K.seq_holds q 0 els h).2 hne

/-! ## Data ranges -/

mutual
theorem dr_sub : ∀ (DR : DataRange) (p : List Nat), DR.isRL = true → DR.wf = true →
    (∀ u ∈ DR.uses, K.GoodUse u) → K.Holds (DR.toRDF p).2 →
    ∀ (lt : Literal) (v : D.Val), K.L lt → D.value lt = some v → DR.ext K.J [.inl v] →
      K.T (.lit lt) R.rdfType (DR.toRDF p).1
  | .datatype DT, p, hrl, _, hg, _, lt, v, hL, hv, hext => by
    obtain ⟨y, hy, hdt⟩ := hext
    simp only [List.cons.injEq, and_true] at hy
    subst hy
    have hrl' : DT ∈ rlDatatypes := by simpa [DataRange.isRL] using hrl
    have hgd : GoodDT D DT := hg (DT, .datatype) (by simp [DataRange.uses])
    show K.M.T _ (cI K.M (.rdf "type")) (cI K.M DT)
    rcases hgd hrl' with rfl | hn
    · exact K.dtType2_on hL hrl' hv (Or.inl rfl)
    · have hl : DT ≠ V.rdfsLiteral := by
        intro h; subst h; simp [D.ndt_literal] at hn
      simp only [Interp.dt, hl, if_false, hn, if_true] at hdt
      obtain ⟨w, hw, hvs⟩ := hdt
      cases hw
      exact K.dtType2_on hL hrl' hv (Or.inr ⟨hn, hvs⟩)
  | .intersectionOf DRs, p, hrl, hwf, hg, hG, lt, v, hL, hv, hext => by
    simp only [DataRange.isRL] at hrl
    simp only [DataRange.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [DataRange.toRDF] at hG ⊢
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hint, hs⟩ := hG
    have hall := (K.seq_holds _ 0 _ hs).1
    have hz := dr_subL DRs (0 :: p) 0 hrl hwf.1.2 (by simpa [DataRange.uses] using hg) hall
    have hne : DataRange.toRDFL (0 :: p) 0 DRs ≠ [] := by
      intro h
      cases DRs with
      | nil => simp at hwf
      | cons _ _ => simp [DataRange.toRDFL] at h
    have hext' : ∀ DR ∈ DRs, DR.ext K.J [.inl v] := (DataRange.extAll_iff K.J DRs _).1 hext
    have hT := Zip2.all (B := fun e : Node × Graph => K.T (.lit lt) R.rdfType e.1)
      (fun _ _ h h' => h lt v hL hv h') hz hext'
    exact clsInt1_ap K.t6 hint (K.listSem_of hne hs) (by
      intro ck hck
      simp only [List.mem_map] at hck
      obtain ⟨e, he, rfl⟩ := hck
      exact hT e he)
  | .unionOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .complementOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .oneOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .datatypeRestriction _ _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
theorem dr_subL : ∀ (DRs : List DataRange) (q : List Nat) (j : Nat),
    DataRange.isRLAll DRs = true → DataRange.wfAll DRs = true →
    (∀ u ∈ DataRange.usesL DRs, K.GoodUse u) →
    (∀ e ∈ DataRange.toRDFL q j DRs, K.Holds e.2) →
    Zip2 (fun DR e => ∀ (lt : Literal) (v : D.Val), K.L lt → D.value lt = some v →
      DR.ext K.J [.inl v] → K.T (.lit lt) R.rdfType (e : Node × Graph).1)
      DRs (DataRange.toRDFL q j DRs)
  | [], _, _, _, _, _, _ => trivial
  | DR :: DRs, q, j, hrl, hwf, hg, hG => by
    simp only [DataRange.isRLAll, Bool.and_eq_true] at hrl
    simp only [DataRange.wfAll, Bool.and_eq_true] at hwf
    simp only [DataRange.toRDFL, List.mem_cons, forall_eq_or_imp] at hG
    simp only [DataRange.usesL, List.mem_append] at hg
    exact ⟨dr_sub DR (j :: q) hrl.1 hwf.1 (fun u hu => hg u (Or.inl hu)) hG.1,
      dr_subL DRs q (j + 1) hrl.2 hwf.2 (fun u hu => hg u (Or.inr hu)) hG.2⟩
end

mutual
theorem dr_super : ∀ (DR : DataRange) (p : List Nat), DR.isRL = true → DR.wf = true →
    (∀ u ∈ DR.uses, K.GoodUse u) → K.Holds (DR.toRDF p).2 →
    ∀ (lt : Literal) (v : D.Val), K.L lt → D.value lt = some v →
      K.T (.lit lt) R.rdfType (DR.toRDF p).1 → DR.ext K.J [.inl v]
  | .datatype DT, p, hrl, _, hg, _, lt, v, hL, hv, hT => by
    refine ⟨_, rfl, ?_⟩
    have hrl' : DT ∈ rlDatatypes := by simpa [DataRange.isRL] using hrl
    have hgd : GoodDT D DT := hg (DT, .datatype) (by simp [DataRange.uses])
    rcases hgd hrl' with rfl | hn
    · simp [Interp.dt]
    · have hl : DT ≠ V.rdfsLiteral := by
        intro h; subst h; simp [D.ndt_literal] at hn
      simp only [Interp.dt, hl, if_false, hn, if_true]
      refine ⟨v, rfl, ?_⟩
      apply Classical.byContradiction
      intro hvs
      exact K.dtNotType_on hL hrl' hv ⟨hn, hvs⟩ hT
  | .intersectionOf DRs, p, hrl, hwf, hg, hG, lt, v, hL, hv, hT => by
    simp only [DataRange.isRL] at hrl
    simp only [DataRange.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [DataRange.toRDF] at hG hT
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hint, hs⟩ := hG
    have hall := (K.seq_holds _ 0 _ hs).1
    have hz := dr_superL DRs (0 :: p) 0 hrl hwf.1.2 (by simpa [DataRange.uses] using hg) hall
    have hne : DataRange.toRDFL (0 :: p) 0 DRs ≠ [] := by
      intro h
      cases DRs with
      | nil => simp at hwf
      | cons _ _ => simp [DataRange.toRDFL] at h
    have hcs := clsInt2_ap K.t6 hint (K.listSem_of hne hs) hT
    apply (DataRange.extAll_iff K.J DRs _).2
    exact Zip2.all_rev (A := fun DR => DR.ext K.J [.inl v])
      (B := fun e : Node × Graph => K.T (.lit lt) R.rdfType e.1)
      (fun _ _ h h' => h lt v hL hv h') hz
      (fun e he => hcs _ (List.mem_map.2 ⟨e, he, rfl⟩))
  | .unionOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .complementOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .oneOf _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
  | .datatypeRestriction _ _, _, hrl, _, _, _, _, _, _, _, _ => by simp [DataRange.isRL] at hrl
theorem dr_superL : ∀ (DRs : List DataRange) (q : List Nat) (j : Nat),
    DataRange.isRLAll DRs = true → DataRange.wfAll DRs = true →
    (∀ u ∈ DataRange.usesL DRs, K.GoodUse u) →
    (∀ e ∈ DataRange.toRDFL q j DRs, K.Holds e.2) →
    Zip2 (fun DR e => ∀ (lt : Literal) (v : D.Val), K.L lt → D.value lt = some v →
      K.T (.lit lt) R.rdfType (e : Node × Graph).1 → DR.ext K.J [.inl v])
      DRs (DataRange.toRDFL q j DRs)
  | [], _, _, _, _, _, _ => trivial
  | DR :: DRs, q, j, hrl, hwf, hg, hG => by
    simp only [DataRange.isRLAll, Bool.and_eq_true] at hrl
    simp only [DataRange.wfAll, Bool.and_eq_true] at hwf
    simp only [DataRange.toRDFL, List.mem_cons, forall_eq_or_imp] at hG
    simp only [DataRange.usesL, List.mem_append] at hg
    exact ⟨dr_super DR (j :: q) hrl.1 hwf.1 (fun u hu => hg u (Or.inl hu)) hG.1,
      dr_superL DRs q (j + 1) hrl.2 hwf.2 (fun u hu => hg u (Or.inr hu)) hG.2⟩
end

/-! ## Class expressions -/

theorem ClassExpr.eq_thing_of_isThing {CE : ClassExpr} (h : CE.isThing = true) :
    CE = .cls V.owlThing := by
  cases CE <;> simp_all [ClassExpr.isThing]

theorem goodCE_of_uses {CE CE' : ClassExpr} (h : K.GoodCE CE)
    (hu : ∀ u ∈ CE'.uses, u ∈ CE.uses) (hl : ∀ lt ∈ CE'.lits, lt ∈ CE.lits) : K.GoodCE CE' :=
  ⟨fun u hu' => h.1 u (hu u hu'), fun lt hlt => h.2 lt (hl lt hlt)⟩

theorem goodCEL_of_uses {CE : ClassExpr} {CEs : List ClassExpr} (h : K.GoodCE CE)
    (hu : ∀ u ∈ ClassExpr.usesL CEs, u ∈ CE.uses)
    (hl : ∀ lt ∈ ClassExpr.litsL CEs, lt ∈ CE.lits) : K.GoodCEL CEs :=
  ⟨fun u hu' => h.1 u (hu u hu'), fun lt hlt => h.2 lt (hl lt hlt)⟩

theorem toRDFL_ne_nil {q : List Nat} {j : Nat} {CEs : List ClassExpr} (h : CEs ≠ []) :
    ClassExpr.toRDFL q j CEs ≠ [] := by
  cases CEs with
  | nil => exact absurd rfl h
  | cons _ _ => simp [ClassExpr.toRDFL]

mutual
theorem ce_sub : ∀ (CE : ClassExpr) (p : List Nat), CE.isSub = true → CE.wf = true →
    K.GoodCE CE → K.Holds (CE.toRDF p).2 →
    ∀ n : Node, CE.ext K.J (K.q n) → K.T n R.rdfType (CE.toRDF p).1
  | .cls C, _, hs, _, _, _, n, he => by
    change K.clsN C n at he
    rcases he with h | ⟨-, -, h⟩
    · subst h; simp [ClassExpr.isSub] at hs
    · exact h
  | .objectIntersectionOf CEs, p, hs, hwf, hg, hG, n, he => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [ClassExpr.toRDF] at hG ⊢
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hint, hsq⟩ := hG
    have hz := ce_subL CEs (0 :: p) 0 hs hwf.2
      (K.goodCEL_of_uses hg (fun u hu => by simpa [ClassExpr.uses] using hu)
        (fun lt hlt => by simpa [ClassExpr.lits] using hlt)) (K.seq_holds _ 0 _ hsq).1
    have hne : ClassExpr.toRDFL (0 :: p) 0 CEs ≠ [] :=
      toRDFL_ne_nil (by intro h; subst h; simp at hwf)
    have hT := Zip2.all (B := fun e : Node × Graph => K.T n R.rdfType e.1)
      (fun _ _ h h' => h n h') hz ((ClassExpr.extAll_iff K.J CEs _).1 he)
    exact clsInt1_ap K.t6 hint (K.listSem_of hne hsq) (by
      intro ck hck
      simp only [List.mem_map] at hck
      obtain ⟨e, he, rfl⟩ := hck
      exact hT e he)
  | .objectUnionOf CEs, p, hs, hwf, hg, hG, n, he => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [ClassExpr.toRDF] at hG ⊢
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, huni, hsq⟩ := hG
    have hz := ce_subL CEs (0 :: p) 0 hs hwf.2
      (K.goodCEL_of_uses hg (fun u hu => by simpa [ClassExpr.uses] using hu)
        (fun lt hlt => by simpa [ClassExpr.lits] using hlt)) (K.seq_holds _ 0 _ hsq).1
    have hne : ClassExpr.toRDFL (0 :: p) 0 CEs ≠ [] :=
      toRDFL_ne_nil (by intro h; subst h; simp at hwf)
    obtain ⟨e, hem, hTe⟩ := Zip2.any (B := fun e : Node × Graph => K.T n R.rdfType e.1)
      (fun _ _ h h' => h n h') hz ((ClassExpr.extAny_iff K.J CEs _).1 he)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hem
    exact clsUni_ap K.t6 (i := i) (by simpa using hi) huni (K.listSem_of hne hsq)
      (by simp only [List.getElem_map]; exact hTe)
  | .objectComplementOf _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectOneOf as, p, _, _, _, hG, n, he => by
    obtain ⟨a, ha, heq⟩ := he
    simp only [ClassExpr.toRDF] at hG ⊢
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hoo, hsq⟩ := hG
    have hne : (as.map fun a => (a.node, ([] : Graph))) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff]
      exact List.ne_nil_of_mem ha
    have := clsOo_ap K.t6 hoo (K.listSem_of hne hsq) (K.val a.node) (by
      simp only [List.map_map, List.mem_map, Function.comp_def]
      exact ⟨a, ha, rfl⟩)
    rw [K.ind_node] at heq
    exact K.rel_s (K.rel_symm (K.q_eq.1 heq)) this
  | .objectSomeValuesFrom P CE, p, hs, hwf, hg, hG, n, he => by
    change ∃ y, K.J.ope P (K.q n) y ∧ CE.ext K.J y at he
    obtain ⟨y, hy, hce⟩ := he
    obtain ⟨m, rfl⟩ := K.q_surj y
    simp only [ClassExpr.toRDF] at hG
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons] at hrest
    obtain ⟨hsvf, hc⟩ := hrest
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    have hnm := (K.ope_iff hgP hP n m).1 hy
    show K.T n R.rdfType (.bnode (.gen p))
    simp only [ClassExpr.isSub, Bool.or_eq_true] at hs
    rcases hs with hth | hsub
    · have := ClassExpr.eq_thing_of_isThing hth
      subst this
      exact clsSvf2_ap K.t6 hsvf hon hnm
    · have hgCE : K.GoodCE CE := K.goodCE_of_uses hg (fun u hu => by simp [ClassExpr.uses, hu])
        (fun lt hlt => by simpa [ClassExpr.lits] using hlt)
      exact clsSvf1_ap K.t6 hsvf hon hnm
        (ce_sub CE (1 :: p) hsub (by simpa [ClassExpr.wf] using hwf) hgCE hc m hce)
  | .objectAllValuesFrom _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectHasValue P a, p, _, _, hg, hG, n, he => by
    change K.J.ope P (K.q n) (K.J.ind a) at he
    rw [K.ind_node] at he
    simp only [ClassExpr.toRDF] at hG
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    exact clsHv2_ap K.t6 (hrest _ (List.mem_singleton_self _)) hon ((K.ope_iff hgP hP n a.node).1 he)
  | .objectHasSelf _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMinCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMaxCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectExactCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMinCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectMaxCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .objectExactCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataSomeValuesFrom Ps DR, p, hs, hwf, hg, hG, n, he => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf] at hwf
    obtain ⟨P, rfl⟩ := single_of_wf hs hwf
    change ∃ ys, K.J.dpRel (K.q n) [P] ys ∧ DR.ext K.J ys at he
    obtain ⟨ys, hrel, hdr⟩ := he
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    simp only [ClassExpr.toRDF] at hG
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons] at hrest
    obtain ⟨hsvf, hd⟩ := hrest
    show K.T n R.rdfType (.bnode (.gen p))
    match ys, hrel with
    | [y], ⟨hy, _⟩ =>
      obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases hgP hy
      have hwf' : DR.wf = true := by
        simp only [Bool.and_eq_true] at hwf; exact hwf.2
      exact clsSvf1_ap K.t6 hsvf hon hlt
        (K.dr_sub DR (1 :: p) hs hwf' (fun u hu => hg.1 u (by simp [ClassExpr.uses, hu])) hd
          lt v hL hv hdr)
    | [], h => exact h.elim
    | _ :: _ :: _, ⟨_, h⟩ => exact h.elim
  | .dataAllValuesFrom _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataHasValue P lt, p, _, _, hg, hG, n, he => by
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    obtain ⟨hsome, hL⟩ := hg.2 lt (by simp [ClassExpr.lits])
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
    change K.J.dp P (K.q n) (K.J.lit lt) at he
    rw [K.lit_J hv] at he
    simp only [ClassExpr.toRDF] at hG
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    exact clsHv2_ap K.t6 (hrest _ (List.mem_singleton_self _)) hon ((K.dp_lit_iff hgP hL hv n).1 he)
  | .dataMinCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMaxCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataExactCardinality _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMinCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataMaxCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
  | .dataExactCardinalityQ _ _ _, _, hs, _, _, _, _, _ => by simp [ClassExpr.isSub] at hs
theorem ce_subL : ∀ (CEs : List ClassExpr) (q : List Nat) (j : Nat),
    ClassExpr.isSubAll CEs = true → ClassExpr.wfAll CEs = true → K.GoodCEL CEs →
    (∀ e ∈ ClassExpr.toRDFL q j CEs, K.Holds e.2) →
    Zip2 (fun CE e => ∀ n : Node, CE.ext K.J (K.q n) → K.T n R.rdfType (e : Node × Graph).1)
      CEs (ClassExpr.toRDFL q j CEs)
  | [], _, _, _, _, _, _ => trivial
  | CE :: CEs, q, j, hs, hwf, hg, hG => by
    simp only [ClassExpr.isSubAll, Bool.and_eq_true] at hs
    simp only [ClassExpr.wfAll, Bool.and_eq_true] at hwf
    simp only [ClassExpr.toRDFL, List.mem_cons, forall_eq_or_imp] at hG
    have hu := hg.1
    have hl := hg.2
    simp only [ClassExpr.usesL, ClassExpr.litsL, List.mem_append] at hu hl
    exact ⟨ce_sub CE (j :: q) hs.1 hwf.1 ⟨fun u h => hu u (Or.inl h), fun lt h => hl lt (Or.inl h)⟩
        hG.1,
      ce_subL CEs q (j + 1) hs.2 hwf.2 ⟨fun u h => hu u (Or.inr h), fun lt h => hl lt (Or.inr h)⟩
        hG.2⟩
end

theorem nnInt_cases {m : Nat} (h : m ≤ 1) : m = 0 ∨ m = 1 := by omega

mutual
theorem ce_super : ∀ (CE : ClassExpr) (p : List Nat), CE.isSuper = true → CE.wf = true →
    K.QD CE.hasQDataMax → K.GoodCE CE → K.Holds (CE.toRDF p).2 →
    ∀ n : Node, K.T n R.rdfType (CE.toRDF p).1 → CE.ext K.J (K.q n)
  | .cls C, _, hs, _, _, hg, _, n, hT => by
    have hgC : K.GoodClass C := hg.1 (C, .cls) (by simp [ClassExpr.uses])
    have hne : C ≠ V.owlThing := by simpa [ClassExpr.isSuper] using hs
    show K.clsN C n
    by_cases hN : C = V.owlNothing
    · subst hN; exact (clsNothing2_ap K.t6 hT).elim
    · exact (K.clsN_iff hgC hne n).2 ⟨hN, hT⟩
  | .objectIntersectionOf CEs, p, hs, hwf, hq, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [ClassExpr.hasQDataMax] at hq
    simp only [ClassExpr.toRDF] at hG hT
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hint, hsq⟩ := hG
    have hz := ce_superL CEs (0 :: p) 0 hs hwf.2 hq
      (K.goodCEL_of_uses hg (fun u hu => by simpa [ClassExpr.uses] using hu)
        (fun lt hlt => by simpa [ClassExpr.lits] using hlt)) (K.seq_holds _ 0 _ hsq).1
    have hne : ClassExpr.toRDFL (0 :: p) 0 CEs ≠ [] :=
      toRDFL_ne_nil (by intro h; subst h; simp at hwf)
    have hcs := clsInt2_ap K.t6 hint (K.listSem_of hne hsq) hT
    apply (ClassExpr.extAll_iff K.J CEs _).2
    exact Zip2.all_rev (A := fun CE => CE.ext K.J (K.q n))
      (B := fun e : Node × Graph => K.T n R.rdfType e.1)
      (fun _ _ h h' => h n h') hz (fun e he => hcs _ (List.mem_map.2 ⟨e, he, rfl⟩))
  | .objectUnionOf _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectComplementOf CE, p, hs, hwf, _, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.toRDF] at hG hT
    rw [K.holds_cons, K.holds_cons] at hG
    obtain ⟨-, hcom, hc⟩ := hG
    show ¬ CE.ext K.J (K.q n)
    intro hce
    have hgCE : K.GoodCE CE := K.goodCE_of_uses hg (fun u hu => by simpa [ClassExpr.uses] using hu)
      (fun lt hlt => by simpa [ClassExpr.lits] using hlt)
    exact clsCom_ap K.t6 hcom hT
      (K.ce_sub CE (0 :: p) hs (by simpa [ClassExpr.wf] using hwf) hgCE hc n hce)
  | .objectOneOf _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectSomeValuesFrom _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectAllValuesFrom P CE, p, hs, hwf, hq, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons] at hrest
    obtain ⟨havf, hc⟩ := hrest
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    have hgCE : K.GoodCE CE := K.goodCE_of_uses hg (fun u hu => by simp [ClassExpr.uses, hu])
      (fun lt hlt => by simpa [ClassExpr.lits] using hlt)
    show ∀ y, K.J.ope P (K.q n) y → CE.ext K.J y
    intro y hy
    obtain ⟨m, rfl⟩ := K.q_surj y
    exact ce_super CE (1 :: p) hs (by simpa [ClassExpr.wf] using hwf)
      (by simpa only [ClassExpr.hasQDataMax] using hq) hgCE hc m
      (clsAvf_ap K.t6 havf hon hT ((K.ope_iff hgP hP n m).1 hy))
  | .objectHasValue P a, p, _, _, _, hg, hG, n, hT => by
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    show K.J.ope P (K.q n) (K.J.ind a)
    rw [K.ind_node]
    exact (K.ope_iff hgP hP n a.node).2 (clsHv1_ap K.t6 (hrest _ (List.mem_singleton_self _)) hon hT)
  | .objectHasSelf _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectMinCardinality _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectMaxCardinality m P, p, hs, _, _, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper, decide_eq_true_eq] at hs
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    have hmx := hrest _ (List.mem_singleton_self _)
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    show AtMost m fun y => K.J.ope P (K.q n) y
    rcases nnInt_cases hs with rfl | rfl
    · apply atMost_zero
      intro y hy
      obtain ⟨m', rfl⟩ := K.q_surj y
      exact clsMaxc1_ap K.t6 hmx hon hT ((K.ope_iff hgP hP n m').1 hy)
    · apply atMost_one
      intro y₁ y₂ h₁ h₂
      obtain ⟨m₁, rfl⟩ := K.q_surj y₁
      obtain ⟨m₂, rfl⟩ := K.q_surj y₂
      exact K.q_eq.2 (Or.inr (clsMaxc2_ap K.t6 hmx hon hT ((K.ope_iff hgP hP n m₁).1 h₁)
        ((K.ope_iff hgP hP n m₂).1 h₂)))
  | .objectExactCardinality _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectMinCardinalityQ _ _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .objectMaxCardinalityQ m P CE, p, hs, hwf, _, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, hP, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons, K.holds_cons] at hrest
    obtain ⟨hmx, honc, hc⟩ := hrest
    have hgP : K.GoodOP P.name := hg.1 (P.name, .objectProperty) (by simp [ClassExpr.uses, OPE.uses])
    show AtMost m fun y => K.J.ope P (K.q n) y ∧ CE.ext K.J y
    rcases hs.2 with hsub | hth
    · have hgCE : K.GoodCE CE := K.goodCE_of_uses hg (fun u hu => by simp [ClassExpr.uses, hu])
        (fun lt hlt => by simpa [ClassExpr.lits] using hlt)
      have hsb := K.ce_sub CE (1 :: p) hsub (by simpa [ClassExpr.wf] using hwf) hgCE hc
      rcases nnInt_cases hs.1 with rfl | rfl
      · apply atMost_zero
        rintro y ⟨hy, hce⟩
        obtain ⟨m', rfl⟩ := K.q_surj y
        exact clsMaxqc1_ap K.t6 hmx hon honc hT ((K.ope_iff hgP hP n m').1 hy) (hsb m' hce)
      · apply atMost_one
        rintro y₁ y₂ ⟨h₁, hc₁⟩ ⟨h₂, hc₂⟩
        obtain ⟨m₁, rfl⟩ := K.q_surj y₁
        obtain ⟨m₂, rfl⟩ := K.q_surj y₂
        exact K.q_eq.2 (Or.inr (clsMaxqc3_ap K.t6 hmx hon honc hT ((K.ope_iff hgP hP n m₁).1 h₁)
          (hsb m₁ hc₁) ((K.ope_iff hgP hP n m₂).1 h₂) (hsb m₂ hc₂)))
    · have := ClassExpr.eq_thing_of_isThing hth
      subst this
      rcases nnInt_cases hs.1 with rfl | rfl
      · apply atMost_zero
        rintro y ⟨hy, -⟩
        obtain ⟨m', rfl⟩ := K.q_surj y
        exact clsMaxqc2_ap K.t6 hmx hon honc hT ((K.ope_iff hgP hP n m').1 hy)
      · apply atMost_one
        rintro y₁ y₂ ⟨h₁, -⟩ ⟨h₂, -⟩
        obtain ⟨m₁, rfl⟩ := K.q_surj y₁
        obtain ⟨m₂, rfl⟩ := K.q_surj y₂
        exact K.q_eq.2 (Or.inr (clsMaxqc4_ap K.t6 hmx hon honc hT ((K.ope_iff hgP hP n m₁).1 h₁)
          ((K.ope_iff hgP hP n m₂).1 h₂)))
  | .objectExactCardinalityQ _ _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .dataSomeValuesFrom _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .dataAllValuesFrom Ps DR, p, hs, hwf, _, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf] at hwf
    obtain ⟨P, rfl⟩ := single_of_wf hs hwf
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons] at hrest
    obtain ⟨havf, hd⟩ := hrest
    have hwf' : DR.wf = true := by
      simp only [Bool.and_eq_true] at hwf; exact hwf.2
    show ∀ ys, K.J.dpRel (K.q n) [P] ys → DR.ext K.J ys
    intro ys hrel
    match ys, hrel with
    | [y], ⟨hy, _⟩ =>
      obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases hgP hy
      exact K.dr_super DR (1 :: p) hs hwf' (fun u hu => hg.1 u (by simp [ClassExpr.uses, hu])) hd
        lt v hL hv (clsAvf_ap K.t6 havf hon hT hlt)
    | [], h => exact h.elim
    | _ :: _ :: _, ⟨_, h⟩ => exact h.elim
  | .dataHasValue P lt, p, _, _, _, hg, hG, n, hT => by
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    obtain ⟨hsome, hL⟩ := hg.2 lt (by simp [ClassExpr.lits])
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    show K.J.dp P (K.q n) (K.J.lit lt)
    rw [K.lit_J hv]
    exact (K.dp_lit_iff hgP hL hv n).2 (clsHv1_ap K.t6 (hrest _ (List.mem_singleton_self _)) hon hT)
  | .dataMinCardinality _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .dataMaxCardinality m P, p, hs, _, _, hg, hG, n, hT => by
    simp only [ClassExpr.isSuper, decide_eq_true_eq] at hs
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    have hmx := hrest _ (List.mem_singleton_self _)
    show AtMost m fun y => K.J.dp P (K.q n) y
    rcases nnInt_cases hs with rfl | rfl
    · apply atMost_zero
      intro y hy
      obtain ⟨lt, v, rfl, -, hv, hlt⟩ := K.dp_cases hgP hy
      exact clsMaxc1_ap K.t6 hmx hon hT hlt
    · apply atMost_one
      intro y₁ y₂ h₁ h₂
      obtain ⟨lt₁, v₁, rfl, hL₁, hv₁, hlt₁⟩ := K.dp_cases hgP h₁
      obtain ⟨lt₂, v₂, rfl, hL₂, hv₂, hlt₂⟩ := K.dp_cases hgP h₂
      rw [K.lit_value_eq hL₁ hL₂ hv₁ hv₂ (clsMaxc2_ap K.t6 hmx hon hT hlt₁ hlt₂)]
  | .dataExactCardinality _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .dataMinCardinalityQ _ _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
  | .dataMaxCardinalityQ m P DR, p, hs, hwf, hq, hg, hG, n, hT => by
    simp only [ClassExpr.hasQDataMax] at hq
    rcases hq with hq | ⟨hr₁, hr₂⟩
    · exact absurd hq (by decide)
    simp only [ClassExpr.isSuper, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true] at hwf
    have hgP : K.GoodDP P := hg.1 (P, .dataProperty) (by simp [ClassExpr.uses])
    simp only [ClassExpr.toRDF] at hG
    change K.T n R.rdfType (.bnode (.gen p)) at hT
    obtain ⟨hon, -, hrest⟩ := K.holds_restriction hG
    rw [K.holds_cons, K.holds_cons] at hrest
    obtain ⟨hmx, hodr, hd⟩ := hrest
    have hsb : ∀ lt v, K.L lt → D.value lt = some v → DR.ext K.J [.inl v] →
        K.T (.lit lt) R.rdfType (DR.toRDF (1 :: p)).1 :=
      K.dr_sub DR (1 :: p) hs.2 hwf.2 (fun u hu => hg.1 u (by simp [ClassExpr.uses, hu])) hd
    show AtMost m fun y => K.J.dp P (K.q n) y ∧ DR.ext K.J [y]
    rcases nnInt_cases hs.1 with rfl | rfl
    · apply atMost_zero
      rintro y ⟨hy, hdr⟩
      obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases hgP hy
      exact clsMaxdqc1_ap hr₁ hmx hon hodr hT hlt (hsb lt v hL hv hdr)
    · apply atMost_one
      rintro y₁ y₂ ⟨h₁, hd₁⟩ ⟨h₂, hd₂⟩
      obtain ⟨lt₁, v₁, rfl, hL₁, hv₁, hlt₁⟩ := K.dp_cases hgP h₁
      obtain ⟨lt₂, v₂, rfl, hL₂, hv₂, hlt₂⟩ := K.dp_cases hgP h₂
      rw [K.lit_value_eq hL₁ hL₂ hv₁ hv₂ (clsMaxdqc2_ap hr₂ hmx hon hodr hT hlt₁
        (hsb lt₁ v₁ hL₁ hv₁ hd₁) hlt₂ (hsb lt₂ v₂ hL₂ hv₂ hd₂))]
  | .dataExactCardinalityQ _ _ _, _, hs, _, _, _, _, _, _ => by simp [ClassExpr.isSuper] at hs
theorem ce_superL : ∀ (CEs : List ClassExpr) (q : List Nat) (j : Nat),
    ClassExpr.isSuperAll CEs = true → ClassExpr.wfAll CEs = true →
    K.QD (ClassExpr.hasQDataMaxL CEs) → K.GoodCEL CEs →
    (∀ e ∈ ClassExpr.toRDFL q j CEs, K.Holds e.2) →
    Zip2 (fun CE e => ∀ n : Node, K.T n R.rdfType (e : Node × Graph).1 → CE.ext K.J (K.q n))
      CEs (ClassExpr.toRDFL q j CEs)
  | [], _, _, _, _, _, _, _ => trivial
  | CE :: CEs, q, j, hs, hwf, hq, hg, hG => by
    simp only [ClassExpr.isSuperAll, Bool.and_eq_true] at hs
    simp only [ClassExpr.wfAll, Bool.and_eq_true] at hwf
    simp only [ClassExpr.hasQDataMaxL] at hq
    simp only [ClassExpr.toRDFL, List.mem_cons, forall_eq_or_imp] at hG
    have hu := hg.1
    have hl := hg.2
    simp only [ClassExpr.usesL, ClassExpr.litsL, List.mem_append] at hu hl
    exact ⟨ce_super CE (j :: q) hs.1 hwf.1 (K.qd_left hq)
        ⟨fun u h => hu u (Or.inl h), fun lt h => hl lt (Or.inl h)⟩ hG.1,
      ce_superL CEs q (j + 1) hs.2 hwf.2 (K.qd_right hq)
        ⟨fun u h => hu u (Or.inr h), fun lt h => hl lt (Or.inr h)⟩ hG.2⟩
end

end Ctx

end Complete
end Full
end OwlRlPr1
