import OwlRlPr1.Full.Complete.Nary

/-!
# Every OWL 2 RL axiom holds in the term interpretation

For an OWL 2 RL axiom whose triples hold in a model `M` of the rules, whose
vocabulary is declared in `M` and whose literals have data values, the
interpretation `Ctx.J` satisfies the axiom (Direct Semantics Tables 5-10).
One lemma per axiom type; `sat_axiom` dispatches.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

mutual
theorem ClassExpr.of_isEquiv : ∀ (CE : ClassExpr), CE.isEquiv = true →
    CE.isSub = true ∧ CE.isSuper = true ∧ CE.hasQDataMax = false
  | .cls C, h => by simp_all [ClassExpr.isEquiv, ClassExpr.isSub, ClassExpr.isSuper, ClassExpr.hasQDataMax]
  | .objectIntersectionOf CEs, h => by
    simp only [ClassExpr.isEquiv] at h
    have := ClassExpr.of_isEquivAll CEs h
    simp only [ClassExpr.isSub, ClassExpr.isSuper, ClassExpr.hasQDataMax]
    exact this
  | .objectHasValue _ _, _ => by simp [ClassExpr.isSub, ClassExpr.isSuper, ClassExpr.hasQDataMax]
  | .dataHasValue _ _, _ => by simp [ClassExpr.isSub, ClassExpr.isSuper, ClassExpr.hasQDataMax]
  | .objectUnionOf _, h | .objectComplementOf _, h | .objectOneOf _, h
  | .objectSomeValuesFrom _ _, h | .objectAllValuesFrom _ _, h | .objectHasSelf _, h
  | .objectMinCardinality _ _, h | .objectMaxCardinality _ _, h | .objectExactCardinality _ _, h
  | .objectMinCardinalityQ _ _ _, h | .objectMaxCardinalityQ _ _ _, h
  | .objectExactCardinalityQ _ _ _, h | .dataSomeValuesFrom _ _, h | .dataAllValuesFrom _ _, h
  | .dataMinCardinality _ _, h | .dataMaxCardinality _ _, h | .dataExactCardinality _ _, h
  | .dataMinCardinalityQ _ _ _, h | .dataMaxCardinalityQ _ _ _, h
  | .dataExactCardinalityQ _ _ _, h => by simp [ClassExpr.isEquiv] at h
theorem ClassExpr.of_isEquivAll : ∀ (CEs : List ClassExpr), ClassExpr.isEquivAll CEs = true →
    ClassExpr.isSubAll CEs = true ∧ ClassExpr.isSuperAll CEs = true ∧
      ClassExpr.hasQDataMaxL CEs = false
  | [], _ => ⟨rfl, rfl, rfl⟩
  | CE :: CEs, h => by
    simp only [ClassExpr.isEquivAll, Bool.and_eq_true] at h
    have h1 := ClassExpr.of_isEquiv CE h.1
    have h2 := ClassExpr.of_isEquivAll CEs h.2
    simp only [ClassExpr.isSubAll, ClassExpr.isSuperAll, ClassExpr.hasQDataMaxL, Bool.and_eq_true,
      Bool.or_eq_false_iff]
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩
end

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- What the axiom-level lemmas need of an axiom at index `k`. -/
structure AxOK (ax : Axiom) (k : Nat) : Prop where
  rl : ax.isRL = true
  wf : ax.wf = true
  qd : K.QD ax.hasQDataMax
  uses : ∀ u ∈ ax.uses, K.GoodUse u
  lits : ∀ lt ∈ ax.lits, (D.value lt).isSome = true ∧ K.L lt
  holds : K.Holds ((ax.toRDF k).mains ++ (ax.toRDF k).side)

theorem args_ce (k : Nat) (CEs : List ClassExpr) :
    args ClassExpr.toRDF k CEs = ClassExpr.toRDFL [0, k] 0 CEs := mapIdx_ce _ _ _

theorem ope_good {ax : Axiom} {k : Nat} (h : K.AxOK ax k) {P : OPE}
    (hP : (P.name, Kind.objectProperty) ∈ ax.uses) : K.GoodOP P.name :=
  h.uses _ hP

/-! ## Class axioms -/

theorem sat_subClassOf {CE₁ CE₂ : ClassExpr} {k : Nat} (h : K.AxOK (.subClassOf CE₁ CE₂) k) :
    K.J.sat (.subClassOf CE₁ CE₂) := by
  have hrl := h.rl; have hwf := h.wf; have hq := h.qd; have hG := h.holds
  simp only [Axiom.isRL, Bool.and_eq_true] at hrl
  simp only [Axiom.wf, Bool.and_eq_true] at hwf
  simp only [Axiom.hasQDataMax] at hq
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hsc, -⟩, h₁, h₂⟩ := hG
  have g₁ : K.GoodCE CE₁ := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simp [Axiom.lits, hl])⟩
  have g₂ : K.GoodCE CE₂ := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simp [Axiom.lits, hl])⟩
  show ∀ x, CE₁.ext K.J x → CE₂.ext K.J x
  intro x hx
  obtain ⟨n, rfl⟩ := K.q_surj x
  exact K.ce_super CE₂ [1, k] hrl.2 hwf.2 (K.qd_right hq) g₂ h₂ n
    (caxSco_ap K.t7 hsc (K.ce_sub CE₁ [0, k] hrl.1 hwf.1 g₁ h₁ n hx))

theorem sat_equivalentClasses {CEs : List ClassExpr} {k : Nat}
    (h : K.AxOK (.equivalentClasses CEs) k) : K.J.sat (.equivalentClasses CEs) := by
  have hrl := h.rl; have hwf := h.wf; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  obtain ⟨hsub, hsup, hq⟩ := ClassExpr.of_isEquivAll CEs hrl
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF, args_ce] at hG
  rw [K.holds_append] at hG
  obtain ⟨hch, hside⟩ := hG
  have hall : ∀ e ∈ ClassExpr.toRDFL [0, k] 0 CEs, K.Holds e.2 := by
    intro e he t ht
    exact hside t (List.mem_flatMap.2 ⟨e, he, ht⟩)
  have gL : K.GoodCEL CEs := ⟨fun u hu => h.uses u (by simpa [Axiom.uses] using hu),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  have hz₁ := K.ce_subL CEs [0, k] 0 hsub hwf.2 gL hall
  have hz₂ := K.ce_superL CEs [0, k] 0 hsup hwf.2 (Or.inl hq) gL hall
  have hlen := Zip2.length_eq hz₁
  generalize ClassExpr.toRDFL [0, k] 0 CEs = els at hz₁ hz₂ hch hlen
  have hS := chain_all_pairs (fun a b : Node => ∀ n, K.T n R.rdfType a ↔ K.T n R.rdfType b)
    (fun _ _ => Iff.rfl) (fun _ _ h n => (h n).symm) (fun _ _ _ h₁ h₂ n => (h₁ n).trans (h₂ n))
    (els.map Prod.fst) (by
      intro i hi n
      have := hch _ (chainPairs_mem (R.owl "equivalentClass") (els.map Prod.fst) i hi)
      exact ⟨fun h => caxEqc1_ap K.t7 this h, fun h => caxEqc2_ap K.t7 this h⟩)
  apply allPairs_of
  intro j l hj hl x
  obtain ⟨n, rfl⟩ := K.q_surj x
  have hj' : j < els.length := by omega
  have hl' : l < els.length := by omega
  have e := hS j l (by simpa using hj') (by simpa using hl') n
  simp only [List.getElem_map] at e
  constructor
  · intro hx
    exact Zip2.get hz₂ l hl hl' n (e.1 (Zip2.get hz₁ j hj hj' n hx))
  · intro hx
    exact Zip2.get hz₂ j hj hj' n (e.2 (Zip2.get hz₁ l hl hl' n hx))

theorem sat_disjointClasses {CEs : List ClassExpr} {k : Nat}
    (h : K.AxOK (.disjointClasses CEs) k) : K.J.sat (.disjointClasses CEs) := by
  have hrl := h.rl; have hwf := h.wf; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF, args_ce] at hG
  have gL : K.GoodCEL CEs := ⟨fun u hu => h.uses u (by simpa [Axiom.uses] using hu),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  have hlenE : (ClassExpr.toRDFL [0, k] 0 CEs).length = CEs.length := by
    rw [← args_ce]; exact mapIdx_length _ _ _ _
  obtain ⟨hall, hcase⟩ := K.disjoint_cases (by omega) hG
  have hz := K.ce_subL CEs [0, k] 0 hrl hwf.2 gL hall
  apply distinctPairs_of
  intro j l hj hl hjl
  have hj' : j < (ClassExpr.toRDFL [0, k] 0 CEs).length := by omega
  have hl' : l < (ClassExpr.toRDFL [0, k] 0 CEs).length := by omega
  have sj := Zip2.get hz j hj hj'
  have sl := Zip2.get hz l hl hl'
  suffices hd : ∀ x, ¬ (CEs[j].ext K.J x ∧ CEs[l].ext K.J x) from
    ⟨hd, fun x hx => hd x ⟨hx.2, hx.1⟩⟩
  rintro x ⟨hxj, hxl⟩
  obtain ⟨n, rfl⟩ := K.q_surj x
  rcases hcase with ⟨h2, hdw⟩ | ⟨-, y, z, hty, hm, hL⟩
  · have : j = 0 ∧ l = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    exact caxDw_ap K.t7 hdw (sj n hxj) (sl n hxl)
  · exact caxAdc_ap K.t7 (i := j) (j := l) hjl (by simpa using hl') hty hm hL
      (by simp only [List.getElem_map]; exact sj n hxj)
      (by simp only [List.getElem_map]; exact sl n hxl)

/-! ## Object property axioms -/

/-- The elements of an argument list of object property expressions. -/
theorem ope_elem_iff {q : List Nat} {Ps : List OPE}
    (hG : ∀ e ∈ mapIdx OPE.toRDF q 0 Ps, K.Holds e.2) (hg : ∀ P ∈ Ps, K.GoodOP P.name)
    (i : Nat) (hi : i < Ps.length) (hi' : i < (mapIdx OPE.toRDF q 0 Ps).length) (n m : Node) :
    K.J.ope Ps[i] (K.q n) (K.q m) ↔ K.T n (mapIdx OPE.toRDF q 0 Ps)[i].1 m := by
  have hh := hG _ (List.getElem_mem hi')
  rw [mapIdx_getElem] at hh ⊢
  exact K.ope_iff (hg _ (List.getElem_mem hi)) hh n m

theorem holds_triplesOf {l : List (Node × Graph)} (h : K.Holds (triplesOf l)) :
    ∀ e ∈ l, K.Holds e.2 :=
  fun e he t ht => h t (List.mem_flatMap.2 ⟨e, he, ht⟩)

theorem goodOP_of_flatMap {ax : Axiom} {k : Nat} (h : K.AxOK ax k) {Ps : List OPE}
    (hs : ∀ u ∈ Ps.flatMap OPE.uses, u ∈ ax.uses) : ∀ P ∈ Ps, K.GoodOP P.name :=
  fun P hP => h.uses (P.name, .objectProperty) (hs _ (List.mem_flatMap.2 ⟨P, hP, by simp [OPE.uses]⟩))

theorem sat_subObjectPropertyOf {P₁ P₂ : OPE} {k : Nat}
    (h : K.AxOK (.subObjectPropertyOf P₁ P₂) k) : K.J.sat (.subObjectPropertyOf P₁ P₂) := by
  have hG := h.holds
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hs, -⟩, h₁, h₂⟩ := hG
  have g₁ := K.ope_good h (P := P₁) (by simp [Axiom.uses, OPE.uses])
  have g₂ := K.ope_good h (P := P₂) (by simp [Axiom.uses, OPE.uses])
  show ∀ x y, K.J.ope P₁ x y → K.J.ope P₂ x y
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact (K.ope_iff g₂ h₂ n m).2 (prpSpo1_ap K.t5 hs ((K.ope_iff g₁ h₁ n m).1 hxy))

theorem sat_equivalentObjectProperties {Ps : List OPE} {k : Nat}
    (h : K.AxOK (.equivalentObjectProperties Ps) k) :
    K.J.sat (.equivalentObjectProperties Ps) := by
  have hG := h.holds
  simp only [Axiom.toRDF, args] at hG
  rw [K.holds_append] at hG
  obtain ⟨hch, hside⟩ := hG
  have hall := K.holds_triplesOf hside
  have hg := K.goodOP_of_flatMap h (Ps := Ps) (fun u hu => by simpa [Axiom.uses] using hu)
  have hlen := mapIdx_length OPE.toRDF [0, k] 0 Ps
  have hS := chain_all_pairs (fun a b : Node => ∀ n m, K.T n a m ↔ K.T n b m)
    (fun _ _ _ => Iff.rfl) (fun _ _ h n m => (h n m).symm)
    (fun _ _ _ h₁ h₂ n m => (h₁ n m).trans (h₂ n m))
    ((mapIdx OPE.toRDF [0, k] 0 Ps).map Prod.fst) (by
      intro i hi n m
      have := hch _ (chainPairs_mem (R.owl "equivalentProperty") _ i hi)
      exact ⟨fun h => prpEqp1_ap K.t5 this h, fun h => prpEqp2_ap K.t5 this h⟩)
  apply allPairs_of
  intro j l hj hl x y
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  have e := hS j l (by simpa [hlen] using hj) (by simpa [hlen] using hl) n m
  simp only [List.getElem_map] at e
  rw [K.ope_elem_iff hall hg j hj (by omega), K.ope_elem_iff hall hg l hl (by omega)]
  exact e

theorem sat_disjointObjectProperties {Ps : List OPE} {k : Nat}
    (h : K.AxOK (.disjointObjectProperties Ps) k) :
    K.J.sat (.disjointObjectProperties Ps) := by
  have hwf := h.wf; have hG := h.holds
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF, args] at hG
  have hg := K.goodOP_of_flatMap h (Ps := Ps) (fun u hu => by simpa [Axiom.uses] using hu)
  have hlen := mapIdx_length OPE.toRDF [0, k] 0 Ps
  obtain ⟨hall, hcase⟩ := K.disjoint_cases (by omega) hG
  apply distinctPairs_of
  intro j l hj hl hjl
  suffices hd : ∀ x y, ¬ (K.J.ope Ps[j] x y ∧ K.J.ope Ps[l] x y) from
    ⟨hd, fun x y hxy => hd x y ⟨hxy.2, hxy.1⟩⟩
  rintro x y ⟨h₁, h₂⟩
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  rw [K.ope_elem_iff hall hg j hj (by omega)] at h₁
  rw [K.ope_elem_iff hall hg l hl (by omega)] at h₂
  rcases hcase with ⟨h2, hdw⟩ | ⟨-, z, w, hty, hm, hL⟩
  · have : j = 0 ∧ l = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this
    exact prpPdw_ap K.t5 hdw h₁ h₂
  · exact prpAdp_ap K.t5 (i := j) (j := l) hjl (by simpa using (show l < _ by omega)) hty hm hL
      (by simp only [List.getElem_map]; exact h₁) (by simp only [List.getElem_map]; exact h₂)

theorem sat_inverseObjectProperties {P₁ P₂ : OPE} {k : Nat}
    (h : K.AxOK (.inverseObjectProperties P₁ P₂) k) : K.J.sat (.inverseObjectProperties P₁ P₂) := by
  have hG := h.holds
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hs, -⟩, h₁, h₂⟩ := hG
  have g₁ := K.ope_good h (P := P₁) (by simp [Axiom.uses, OPE.uses])
  have g₂ := K.ope_good h (P := P₂) (by simp [Axiom.uses, OPE.uses])
  show ∀ x y, K.J.ope P₁ x y ↔ K.J.ope P₂ y x
  intro x y
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  rw [K.ope_iff g₁ h₁ n m, K.ope_iff g₂ h₂ m n]
  exact ⟨fun h => prpInv1_ap K.t5 hs h, fun h => prpInv2_ap K.t5 hs h⟩

theorem sat_objectPropertyDomain {P : OPE} {CE : ClassExpr} {k : Nat}
    (h : K.AxOK (.objectPropertyDomain P CE) k) : K.J.sat (.objectPropertyDomain P CE) := by
  have hrl := h.rl; have hwf := h.wf; have hq := h.qd; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf] at hwf
  simp only [Axiom.hasQDataMax] at hq
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hs, -⟩, h₁, h₂⟩ := hG
  have g₁ := K.ope_good h (P := P) (by simp [Axiom.uses, OPE.uses])
  have g₂ : K.GoodCE CE := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  show ∀ x y, K.J.ope P x y → CE.ext K.J x
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact K.ce_super CE [1, k] hrl hwf hq g₂ h₂ n (prpDom_ap K.t5 hs ((K.ope_iff g₁ h₁ n m).1 hxy))

theorem sat_objectPropertyRange {P : OPE} {CE : ClassExpr} {k : Nat}
    (h : K.AxOK (.objectPropertyRange P CE) k) : K.J.sat (.objectPropertyRange P CE) := by
  have hrl := h.rl; have hwf := h.wf; have hq := h.qd; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf] at hwf
  simp only [Axiom.hasQDataMax] at hq
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hs, -⟩, h₁, h₂⟩ := hG
  have g₁ := K.ope_good h (P := P) (by simp [Axiom.uses, OPE.uses])
  have g₂ : K.GoodCE CE := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  show ∀ x y, K.J.ope P x y → CE.ext K.J y
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact K.ce_super CE [1, k] hrl hwf hq g₂ h₂ m (prpRng_ap K.t5 hs ((K.ope_iff g₁ h₁ n m).1 hxy))

/-- The characteristic axioms: their main triple and the expression's triples. -/
theorem char_parts {P : OPE} {k : Nat} {c : Node} {ax : Axiom} (h : K.AxOK ax k)
    (hax : (ax.toRDF k).mains ++ (ax.toRDF k).side =
      ⟨(P.toRDF [0, k]).1, R.rdfType, c⟩ :: (P.toRDF [0, k]).2)
    (hu : (P.name, Kind.objectProperty) ∈ ax.uses) :
    K.T (P.toRDF [0, k]).1 R.rdfType c ∧ K.Holds (P.toRDF [0, k]).2 ∧ K.GoodOP P.name := by
  have hG := h.holds
  rw [hax, K.holds_cons] at hG
  exact ⟨hG.1, hG.2, K.ope_good h hu⟩

theorem sat_functionalObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.functionalObjectProperty P) k) : K.J.sat (.functionalObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "FunctionalProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x y₁ y₂, K.J.ope P x y₁ → K.J.ope P x y₂ → y₁ = y₂
  intro x y₁ y₂ h₁ h₂
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m₁, rfl⟩ := K.q_surj y₁
  obtain ⟨m₂, rfl⟩ := K.q_surj y₂
  exact K.q_eq.2 (Or.inr (prpFp_ap K.t5 hc ((K.ope_iff g hP n m₁).1 h₁) ((K.ope_iff g hP n m₂).1 h₂)))

theorem sat_inverseFunctionalObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.inverseFunctionalObjectProperty P) k) :
    K.J.sat (.inverseFunctionalObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "InverseFunctionalProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x₁ x₂ y, K.J.ope P x₁ y → K.J.ope P x₂ y → x₁ = x₂
  intro x₁ x₂ y h₁ h₂
  obtain ⟨n₁, rfl⟩ := K.q_surj x₁
  obtain ⟨n₂, rfl⟩ := K.q_surj x₂
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact K.q_eq.2 (Or.inr (prpIfp_ap K.t5 hc ((K.ope_iff g hP n₁ m).1 h₁) ((K.ope_iff g hP n₂ m).1 h₂)))

theorem sat_irreflexiveObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.irreflexiveObjectProperty P) k) : K.J.sat (.irreflexiveObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "IrreflexiveProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x, ¬ K.J.ope P x x
  intro x hx
  obtain ⟨n, rfl⟩ := K.q_surj x
  exact prpIrp_ap K.t5 hc ((K.ope_iff g hP n n).1 hx)

theorem sat_symmetricObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.symmetricObjectProperty P) k) : K.J.sat (.symmetricObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "SymmetricProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x y, K.J.ope P x y → K.J.ope P y x
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact (K.ope_iff g hP m n).2 (prpSymp_ap K.t5 hc ((K.ope_iff g hP n m).1 hxy))

theorem sat_asymmetricObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.asymmetricObjectProperty P) k) : K.J.sat (.asymmetricObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "AsymmetricProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x y, K.J.ope P x y → ¬ K.J.ope P y x
  intro x y hxy hyx
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  exact prpAsyp_ap K.t5 hc ((K.ope_iff g hP n m).1 hxy) ((K.ope_iff g hP m n).1 hyx)

theorem sat_transitiveObjectProperty {P : OPE} {k : Nat}
    (h : K.AxOK (.transitiveObjectProperty P) k) : K.J.sat (.transitiveObjectProperty P) := by
  obtain ⟨hc, hP, g⟩ := K.char_parts h (c := R.owl "TransitiveProperty") rfl
    (by simp [Axiom.uses, OPE.uses])
  show ∀ x y z, K.J.ope P x y → K.J.ope P y z → K.J.ope P x z
  intro x y z hxy hyz
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  obtain ⟨l, rfl⟩ := K.q_surj z
  exact (K.ope_iff g hP n l).2
    (prpTrp_ap K.t5 hc ((K.ope_iff g hP n m).1 hxy) ((K.ope_iff g hP m l).1 hyz))

/-! ## Data property axioms -/

/-- Moving data values along an implication between triples. -/
theorem dp_transfer {P Q : IRI} (gP : K.GoodDP P) (gQ : K.GoodDP Q)
    (hT : ∀ n o, K.T n (.iri P) o → K.T n (.iri Q) o) :
    ∀ x y, K.J.dp P x y → K.J.dp Q x y := by
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases gP hxy
  exact (K.dp_lit_iff gQ hL hv n).2 (hT _ _ hlt)

theorem goodDP_of {ax : Axiom} {k : Nat} (h : K.AxOK ax k) {P : IRI}
    (hP : (P, Kind.dataProperty) ∈ ax.uses) : K.GoodDP P := h.uses _ hP

theorem sat_subDataPropertyOf {P₁ P₂ : IRI} {k : Nat}
    (h : K.AxOK (.subDataPropertyOf P₁ P₂) k) : K.J.sat (.subDataPropertyOf P₁ P₂) := by
  have hG := h.holds
  simp only [Axiom.toRDF, List.append_nil] at hG
  have hs := hG _ (List.mem_singleton_self _)
  exact K.dp_transfer (K.goodDP_of h (by simp [Axiom.uses, dpUses]))
    (K.goodDP_of h (by simp [Axiom.uses, dpUses])) (fun _ _ ht => prpSpo1_ap K.t5 hs ht)

theorem sat_equivalentDataProperties {Ps : List IRI} {k : Nat}
    (h : K.AxOK (.equivalentDataProperties Ps) k) : K.J.sat (.equivalentDataProperties Ps) := by
  have hG := h.holds
  simp only [Axiom.toRDF, List.append_nil] at hG
  have hg : ∀ P ∈ Ps, K.GoodDP P := fun P hP => K.goodDP_of h (by simp [Axiom.uses, dpUses, hP])
  have hS := chain_all_pairs (fun a b : Node => ∀ n m, K.T n a m ↔ K.T n b m)
    (fun _ _ _ => Iff.rfl) (fun _ _ h n m => (h n m).symm)
    (fun _ _ _ h₁ h₂ n m => (h₁ n m).trans (h₂ n m)) (Ps.map Node.iri) (by
      intro i hi n m
      have := hG _ (chainPairs_mem (R.owl "equivalentProperty") _ i hi)
      exact ⟨fun h => prpEqp1_ap K.t5 this h, fun h => prpEqp2_ap K.t5 this h⟩)
  apply allPairs_of
  intro j l hj hl x y
  have e := hS j l (by simpa using hj) (by simpa using hl)
  simp only [List.getElem_map] at e
  exact ⟨K.dp_transfer (hg _ (List.getElem_mem hj)) (hg _ (List.getElem_mem hl))
      (fun n o => (e n o).1) x y,
    K.dp_transfer (hg _ (List.getElem_mem hl)) (hg _ (List.getElem_mem hj))
      (fun n o => (e n o).2) x y⟩

theorem sat_disjointDataProperties {Ps : List IRI} {k : Nat}
    (h : K.AxOK (.disjointDataProperties Ps) k) : K.J.sat (.disjointDataProperties Ps) := by
  have hwf := h.wf; have hG := h.holds
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF] at hG
  have hg : ∀ P ∈ Ps, K.GoodDP P := fun P hP => K.goodDP_of h (by simp [Axiom.uses, dpUses, hP])
  obtain ⟨-, hcase⟩ := K.disjoint_cases (by simpa using hwf.1) hG
  apply distinctPairs_of
  intro j l hj hl hjl
  suffices hd : ∀ x y, ¬ (K.J.dp Ps[j] x y ∧ K.J.dp Ps[l] x y) from
    ⟨hd, fun x y hxy => hd x y ⟨hxy.2, hxy.1⟩⟩
  rintro x y ⟨h₁, h₂⟩
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases (hg _ (List.getElem_mem hj)) h₁
  have h₂' := (K.dp_lit_iff (hg _ (List.getElem_mem hl)) hL hv n).1 h₂
  rcases hcase with ⟨h2, hdw⟩ | ⟨-, z, w, hty, hm, hL⟩
  · have : j = 0 ∧ l = 1 := by simp at h2; omega
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.getElem_map] at hdw
    exact prpPdw_ap K.t5 hdw hlt h₂'
  · exact prpAdp_ap K.t5 (i := j) (j := l) hjl (by simpa using hl) hty hm hL
      (by simp only [List.getElem_map]; exact hlt) (by simp only [List.getElem_map]; exact h₂')

theorem sat_dataPropertyDomain {P : IRI} {CE : ClassExpr} {k : Nat}
    (h : K.AxOK (.dataPropertyDomain P CE) k) : K.J.sat (.dataPropertyDomain P CE) := by
  have hrl := h.rl; have hwf := h.wf; have hq := h.qd; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf] at hwf
  simp only [Axiom.hasQDataMax] at hq
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons] at hG
  obtain ⟨⟨hs, -⟩, h₂⟩ := hG
  have g₁ := K.goodDP_of h (P := P) (by simp [Axiom.uses])
  have g₂ : K.GoodCE CE := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  show ∀ x y, K.J.dp P x y → CE.ext K.J x
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨lt, v, rfl, -, hv, hlt⟩ := K.dp_cases g₁ hxy
  exact K.ce_super CE [1, k] hrl hwf hq g₂ h₂ n (prpDom_ap K.t5 hs hlt)

theorem sat_dataPropertyRange {P : IRI} {DR : DataRange} {k : Nat}
    (h : K.AxOK (.dataPropertyRange P DR) k) : K.J.sat (.dataPropertyRange P DR) := by
  have hrl := h.rl; have hwf := h.wf; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf, Bool.and_eq_true] at hwf
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons] at hG
  obtain ⟨⟨hs, -⟩, h₂⟩ := hG
  have g₁ := K.goodDP_of h (P := P) (by simp [Axiom.uses])
  show ∀ x y, K.J.dp P x y → DR.ext K.J [y]
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases g₁ hxy
  exact K.dr_super DR [1, k] hrl hwf.2 (fun u hu => h.uses u (by simp [Axiom.uses, hu])) h₂ lt v hL
    hv (prpRng_ap K.t5 hs hlt)

theorem sat_functionalDataProperty {P : IRI} {k : Nat}
    (h : K.AxOK (.functionalDataProperty P) k) : K.J.sat (.functionalDataProperty P) := by
  have hG := h.holds
  simp only [Axiom.toRDF, List.append_nil] at hG
  have hc := hG _ (List.mem_singleton_self _)
  have g := K.goodDP_of h (P := P) (by simp [Axiom.uses])
  show ∀ x y₁ y₂, K.J.dp P x y₁ → K.J.dp P x y₂ → y₁ = y₂
  intro x y₁ y₂ h₁ h₂
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨lt₁, v₁, rfl, hL₁, hv₁, hlt₁⟩ := K.dp_cases g h₁
  obtain ⟨lt₂, v₂, rfl, hL₂, hv₂, hlt₂⟩ := K.dp_cases g h₂
  rw [K.lit_value_eq hL₁ hL₂ hv₁ hv₂ (prpFp_ap K.t5 hc hlt₁ hlt₂)]

/-! ## Assertions -/

theorem sat_sameIndividual {as : List Individual} {k : Nat}
    (h : K.AxOK (.sameIndividual as) k) : K.J.sat (.sameIndividual as) := by
  have hG := h.holds
  simp only [Axiom.toRDF, List.append_nil] at hG
  apply allPairs_of
  exact chain_all_pairs (fun a b : Individual => K.J.ind a = K.J.ind b) (fun _ => rfl)
    (fun _ _ h => h.symm) (fun _ _ _ h₁ h₂ => h₁.trans h₂) as (by
      intro i hi
      have := hG _ (chainPairs_mem (R.owl "sameAs") (as.map Individual.node) i (by simpa using hi))
      simp only [List.getElem_map] at this
      rw [K.ind_node, K.ind_node]
      exact K.q_eq.2 (Or.inr this))

theorem sat_differentIndividuals {as : List Individual} {k : Nat}
    (h : K.AxOK (.differentIndividuals as) k) : K.J.sat (.differentIndividuals as) := by
  have hwf := h.wf; have hG := h.holds
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF] at hG
  obtain ⟨-, hcase⟩ := K.disjoint_cases (by simpa using hwf.1) hG
  apply distinctPairs_of
  intro j l hj hl hjl
  suffices hd : K.J.ind as[j] ≠ K.J.ind as[l] from ⟨hd, fun h => hd h.symm⟩
  rw [K.ind_node, K.ind_node]
  intro heq
  have hr := K.q_eq.1 heq
  rcases hcase with ⟨h2, hdf⟩ | ⟨-, z, w, hty, hm, hL⟩
  · have : j = 0 ∧ l = 1 := by simp at h2; omega
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.getElem_map] at hdf
    rcases hr with he | hsa
    · rw [he] at hdf
      exact eqDiff1_ap K.t4 (eqRef_s K.t4 hdf) hdf
    · exact eqDiff1_ap K.t4 hsa hdf
  · refine eqDiff2_ap K.t4 (i := j) (j := l) hjl (by simpa using hl) hty hm hL ?_
    simp only [List.getElem_map]
    rcases hr with he | hsa
    · rw [he]
      obtain ⟨c, hc⟩ := K.listSem_first hL (K.val as[l].node)
        (List.mem_map.2 ⟨(as[l].node, []), List.mem_map.2 ⟨as[l], List.getElem_mem hl, rfl⟩, rfl⟩)
      exact eqRef_o K.t4 hc
    · exact hsa

theorem sat_classAssertion {CE : ClassExpr} {a : Individual} {k : Nat}
    (h : K.AxOK (.classAssertion CE a) k) : K.J.sat (.classAssertion CE a) := by
  have hrl := h.rl; have hwf := h.wf; have hq := h.qd; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf] at hwf
  simp only [Axiom.hasQDataMax] at hq
  simp only [Axiom.toRDF] at hG
  rw [K.holds_append, K.holds_cons] at hG
  obtain ⟨⟨hm, -⟩, hc⟩ := hG
  have g : K.GoodCE CE := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  show CE.ext K.J (K.J.ind a)
  rw [K.ind_node]
  exact K.ce_super CE [1, k] hrl hwf hq g hc a.node hm

theorem sat_objectPropertyAssertion {P : OPE} {a₁ a₂ : Individual} {k : Nat}
    (h : K.AxOK (.objectPropertyAssertion P a₁ a₂) k) : K.J.sat (.objectPropertyAssertion P a₁ a₂) := by
  have hG := h.holds
  have g := K.ope_good h (P := P) (by simp [Axiom.uses, OPE.uses])
  show K.J.ope P (K.J.ind a₁) (K.J.ind a₂)
  rw [K.ind_node, K.ind_node]
  cases P with
  | op P =>
    simp only [Axiom.toRDF, List.append_nil] at hG
    exact (K.opN_iff g _ _).2 (hG _ (List.mem_singleton_self _))
  | inv P =>
    simp only [Axiom.toRDF, List.append_nil] at hG
    exact (K.opN_iff (P := P) g _ _).2 (hG _ (List.mem_singleton_self _))

theorem sat_negativeObjectPropertyAssertion {P : OPE} {a₁ a₂ : Individual} {k : Nat}
    (h : K.AxOK (.negativeObjectPropertyAssertion P a₁ a₂) k) :
    K.J.sat (.negativeObjectPropertyAssertion P a₁ a₂) := by
  have hG := h.holds
  have g := K.ope_good h (P := P) (by simp [Axiom.uses, OPE.uses])
  simp only [Axiom.toRDF, List.nil_append] at hG
  rw [K.holds_cons, K.holds_cons, K.holds_cons, K.holds_cons] at hG
  obtain ⟨-, hs, hap, ht, ho⟩ := hG
  show ¬ K.J.ope P (K.J.ind a₁) (K.J.ind a₂)
  rw [K.ind_node, K.ind_node]
  intro hp
  exact prpNpa1_ap K.t5 hs hap ht ((K.ope_iff g ho _ _).1 hp)

theorem sat_dataPropertyAssertion {P : IRI} {a : Individual} {lt : Literal} {k : Nat}
    (h : K.AxOK (.dataPropertyAssertion P a lt) k) : K.J.sat (.dataPropertyAssertion P a lt) := by
  have hG := h.holds
  have g := K.goodDP_of h (P := P) (by simp [Axiom.uses])
  obtain ⟨hsome, hL⟩ := h.lits lt (by simp [Axiom.lits])
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
  simp only [Axiom.toRDF, List.append_nil] at hG
  show K.J.dp P (K.J.ind a) (K.J.lit lt)
  rw [K.ind_node, K.lit_J hv]
  exact (K.dp_lit_iff g hL hv _).2 (hG _ (List.mem_singleton_self _))

theorem sat_negativeDataPropertyAssertion {P : IRI} {a : Individual} {lt : Literal} {k : Nat}
    (h : K.AxOK (.negativeDataPropertyAssertion P a lt) k) :
    K.J.sat (.negativeDataPropertyAssertion P a lt) := by
  have hG := h.holds
  have g := K.goodDP_of h (P := P) (by simp [Axiom.uses])
  obtain ⟨hsome, hL⟩ := h.lits lt (by simp [Axiom.lits])
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
  simp only [Axiom.toRDF, List.nil_append] at hG
  rw [K.holds_cons, K.holds_cons, K.holds_cons, K.holds_cons] at hG
  obtain ⟨-, hs, hap, ht, -⟩ := hG
  show ¬ K.J.dp P (K.J.ind a) (K.J.lit lt)
  rw [K.ind_node, K.lit_J hv]
  intro hp
  exact prpNpa2_ap K.t5 hs hap ht ((K.dp_lit_iff g hL hv _).1 hp)

/-! ## Keys -/

theorem list_choice {α β : Type} (P : α → β → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) →
      ∃ bs : List β, bs.length = l.length ∧ ∀ i (hi : i < l.length) (hi' : i < bs.length), P l[i] bs[i]
  | [], _ => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨bs, hl, hbs⟩ := list_choice P l (fun a' ha' => h a' (by simp [ha']))
    refine ⟨b :: bs, by simp [hl], ?_⟩
    intro i hi hi'
    cases i with
    | zero => exact hb
    | succ i => exact hbs i (by simpa using hi) (by simpa using hi')

theorem sat_hasKey (h19 : ∀ n, 1 ≤ n → (Rules.prpKey n).Holds K.M) {CE : ClassExpr}
    {ops : List OPE} {dps : List IRI} {k : Nat}
    (h : K.AxOK (.hasKey CE ops dps) k) : K.J.sat (.hasKey CE ops dps) := by
  have hrl := h.rl; have hwf := h.wf; have hG := h.holds
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF, args] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hk, -⟩, hc, hs⟩ := hG
  have g : K.GoodCE CE := ⟨fun u hu => h.uses u (by simp [Axiom.uses, hu]),
    fun lt hl => h.lits lt (by simpa [Axiom.lits] using hl)⟩
  have hgo : ∀ P ∈ ops, K.GoodOP P.name := K.goodOP_of_flatMap h (Ps := ops)
    (fun u hu => by simp only [Axiom.uses, List.mem_append]; exact Or.inl (Or.inr hu))
  have hgd : ∀ P ∈ dps, K.GoodDP P := fun P hP => K.goodDP_of h (by
    simp only [Axiom.uses, List.mem_append, dpUses, List.mem_map]
    exact Or.inr ⟨P, hP, rfl⟩)
  have hall := (K.seq_holds _ 0 _ hs).1
  have hlenops := mapIdx_length OPE.toRDF [0, k] 0 ops
  have hkl : 1 ≤ ops.length + dps.length := hwf.1.1.2
  have hne : mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph))) ≠ [] := by
    intro he
    have h1 : (mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph)))).length
        = ops.length + dps.length := by
      rw [List.length_append, hlenops, List.length_map]
    rw [he, List.length_nil] at h1
    omega
  have hL := K.listSem_of hne hs
  show ∀ x y, CE.ext K.J x → K.J.named x → CE.ext K.J y → K.J.named y →
    (∀ P ∈ ops, ∃ z, K.J.ope P x z ∧ K.J.ope P y z ∧ K.J.named z) →
    (∀ P ∈ dps, ∃ w, K.J.dp P x w ∧ K.J.dp P y w) → x = y
  intro x y hx _ hy _ hops hdps
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  have hxT := K.ce_sub CE [1, k] hrl hwf.1.1.1 g hc n hx
  have hyT := K.ce_sub CE [1, k] hrl hwf.1.1.1 g hc m hy
  obtain ⟨zs, hzl, hz⟩ := list_choice (fun (e : Node × Graph) (z : Node) => K.T n e.1 z ∧ K.T m e.1 z)
    (mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph)))) (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hi' : i < ops.length := by omega
        obtain ⟨z, hz₁, hz₂, -⟩ := hops ops[i] (List.getElem_mem hi')
        obtain ⟨z', rfl⟩ := K.q_surj z
        have hh := hall _ (List.mem_append.2 (Or.inl (List.getElem_mem hi)))
        rw [K.ope_elem_iff (fun e he => hall e (List.mem_append.2 (Or.inl he))) hgo i hi' hi]
          at hz₁ hz₂
        exact ⟨z', hz₁, hz₂⟩
      · simp only [List.mem_map] at he
        obtain ⟨P, hP, rfl⟩ := he
        obtain ⟨w, hw₁, hw₂⟩ := hdps P hP
        obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases (hgd P hP) hw₁
        exact ⟨.lit lt, hlt, (K.dp_lit_iff (hgd P hP) hL hv m).1 hw₂⟩)
  refine K.q_eq.2 (Or.inr (prpKey_ap h19 (zs := zs.map K.val) (by simp [hzl]) hk hL hxT hyT ?_))
  intro i hi
  simp only [List.getElem_map]
  have hi' : i < (mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph)))).length := by
    simpa using hi
  exact hz i hi' (by omega)

/-! ## Property chains -/

theorem chain_nodes (q : List Nat) : ∀ (ch : List OPE) (j : Nat) (n : Node) (y : K.J.Obj),
    (∀ P ∈ ch, K.GoodOP P.name) → (∀ e ∈ mapIdx OPE.toRDF q j ch, K.Holds e.2) →
    K.J.chain ch (K.q n) y →
    ∃ us : List Node, ∃ hl : us.length = ch.length + 1, us[0]'(by omega) = n ∧
      y = K.q (us[ch.length]'(by omega)) ∧
      ∀ i (hi : i < ch.length), K.T (us[i]'(by omega))
        ((mapIdx OPE.toRDF q j ch)[i]'(by rw [mapIdx_length]; exact hi)).1 (us[i + 1]'(by omega))
  | [], _, n, _, _, _, hc => ⟨[n], rfl, rfl, hc.symm, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | P :: Ps, j, n, y, hg, hG, hc => by
    obtain ⟨y', hP, hrest⟩ := hc
    obtain ⟨m, rfl⟩ := K.q_surj y'
    have hG0 : K.Holds (P.toRDF (j :: q)).2 := hG _ (by simp [mapIdx])
    have hnm := (K.ope_iff (hg P (by simp)) hG0 n m).1 hP
    obtain ⟨us, hl, h0, hy, hs⟩ := chain_nodes q Ps (j + 1) m y
      (fun P hP => hg P (by simp [hP])) (fun e he => hG e (by simp [mapIdx, he])) hrest
    refine ⟨n :: us, by simp [hl], rfl, by simpa using hy, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [mapIdx, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
      rw [h0]; exact hnm
    | succ i =>
      simp only [mapIdx, List.getElem_cons_succ]
      exact hs i (by simpa using hi)

theorem sat_subObjectPropertyChainOf {ch : List OPE} {P : OPE} {k : Nat}
    (h : K.AxOK (.subObjectPropertyChainOf ch P) k) : K.J.sat (.subObjectPropertyChainOf ch P) := by
  have hwf := h.wf; have hG := h.holds
  simp only [Axiom.wf, decide_eq_true_eq] at hwf
  simp only [Axiom.toRDF, args] at hG
  rw [K.holds_append, K.holds_cons, K.holds_append] at hG
  obtain ⟨⟨hpca, -⟩, ho, hs⟩ := hG
  have g := K.ope_good h (P := P) (by simp [Axiom.uses, OPE.uses])
  have hgc : ∀ Q ∈ ch, K.GoodOP Q.name := K.goodOP_of_flatMap h (Ps := ch)
    (fun u hu => by simp only [Axiom.uses, List.mem_append]; exact Or.inl hu)
  have hall := (K.seq_holds _ 0 _ hs).1
  have hlen := mapIdx_length OPE.toRDF [0, k] 0 ch
  have hne : mapIdx OPE.toRDF [0, k] 0 ch ≠ [] := by
    intro he
    have h1 := hlen
    rw [he, List.length_nil] at h1
    omega
  have hL := K.listSem_of hne hs
  show ∀ x y, K.J.chain ch x y → K.J.ope P x y
  intro x y hxy
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨us, hl, h0, hy, hstep⟩ := K.chain_nodes [0, k] ch 0 n y hgc hall hxy
  have := prpSpo2_ap K.t5 (us := us.map K.val) (by simp [hl, hlen]) hpca hL (by
    intro i hi
    simp only [List.getElem_map]
    exact hstep i (by simpa [hlen] using hi))
  simp only [List.getElem_map, List.length_map, hlen] at this
  rw [h0] at this
  rw [hy]
  exact (K.ope_iff g ho n _).2 this

/-! ## All axioms -/

theorem sat_axiom {ax : Axiom} {k : Nat} (h : K.AxOK ax k)
    (hdd : ∀ DT DR, ax = .datatypeDefinition DT DR → K.J.sat ax)
    (hhk : ∀ CE ops dps, ax = .hasKey CE ops dps → K.J.sat ax) : K.J.sat ax := by
  cases ax with
  | declaration _ => trivial
  | subClassOf => exact K.sat_subClassOf h
  | equivalentClasses => exact K.sat_equivalentClasses h
  | disjointClasses => exact K.sat_disjointClasses h
  | disjointUnion => exact absurd h.rl (by simp [Axiom.isRL])
  | subObjectPropertyOf => exact K.sat_subObjectPropertyOf h
  | subObjectPropertyChainOf => exact K.sat_subObjectPropertyChainOf h
  | equivalentObjectProperties => exact K.sat_equivalentObjectProperties h
  | disjointObjectProperties => exact K.sat_disjointObjectProperties h
  | inverseObjectProperties => exact K.sat_inverseObjectProperties h
  | objectPropertyDomain => exact K.sat_objectPropertyDomain h
  | objectPropertyRange => exact K.sat_objectPropertyRange h
  | functionalObjectProperty => exact K.sat_functionalObjectProperty h
  | inverseFunctionalObjectProperty => exact K.sat_inverseFunctionalObjectProperty h
  | reflexiveObjectProperty => exact absurd h.rl (by simp [Axiom.isRL])
  | irreflexiveObjectProperty => exact K.sat_irreflexiveObjectProperty h
  | symmetricObjectProperty => exact K.sat_symmetricObjectProperty h
  | asymmetricObjectProperty => exact K.sat_asymmetricObjectProperty h
  | transitiveObjectProperty => exact K.sat_transitiveObjectProperty h
  | subDataPropertyOf => exact K.sat_subDataPropertyOf h
  | equivalentDataProperties => exact K.sat_equivalentDataProperties h
  | disjointDataProperties => exact K.sat_disjointDataProperties h
  | dataPropertyDomain => exact K.sat_dataPropertyDomain h
  | dataPropertyRange => exact K.sat_dataPropertyRange h
  | functionalDataProperty => exact K.sat_functionalDataProperty h
  | datatypeDefinition DT DR => exact hdd DT DR rfl
  | hasKey CE ops dps => exact hhk CE ops dps rfl
  | sameIndividual => exact K.sat_sameIndividual h
  | differentIndividuals => exact K.sat_differentIndividuals h
  | classAssertion => exact K.sat_classAssertion h
  | objectPropertyAssertion => exact K.sat_objectPropertyAssertion h
  | negativeObjectPropertyAssertion => exact K.sat_negativeObjectPropertyAssertion h
  | dataPropertyAssertion => exact K.sat_dataPropertyAssertion h
  | negativeDataPropertyAssertion => exact K.sat_negativeDataPropertyAssertion h
  | annotationAssertion => trivial
  | subAnnotationPropertyOf => trivial
  | annotationPropertyDomain => trivial
  | annotationPropertyRange => trivial

end Ctx

end Complete
end Full
end OwlRlPr1
