import OwlRlPr1.Full.Sound.Rules

/-!
# Class expressions of O1 in the structure

`Good c CE` collects what the structure needs of a class expression of O1:
its properties have the right kind, its classes are classes, its
individuals are kept objects, its literals have values, its data ranges are
RL data ranges. `good_sub`, `good_super` and `good_equiv` derive it from
the hypotheses on O1 for the three RL sorts.

The correspondence with the Direct Semantics: the extension `cx` of a
subclass expression lies inside its Direct extension (`sub_ok`), and the
Direct extension of a superclass expression, on kept objects, lies inside
`cx` (`sup_ok`). Equivalence expressions have both (`equiv_ok`). With
`keep` = NAMED this is all the structure can promise: an existential
restriction in `cx` asks for a NAMED witness.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace Sound

variable (c : Ctx)

open Dom

/-- An individual of O1 denotes the kept object `(a)J`. -/
def IndOK (a : Individual) : Prop := ∃ h, valInd c a = .obj ⟨c.J.ind a, h⟩

mutual
def GoodDR : DataRange → Prop
  | .datatype DT => DT ∈ rlDatatypes
  | .intersectionOf DRs => DRs ≠ [] ∧ GoodDRAll DRs
  | _ => False
def GoodDRAll : List DataRange → Prop
  | [] => True
  | DR :: DRs => GoodDR DR ∧ GoodDRAll DRs
end

mutual
def Good : ClassExpr → Prop
  | .cls C => C = V.owlThing ∨ C = V.owlNothing ∨
      (C.isReserved = false ∧ (C, Kind.cls) ∈ c.O.uses ∧ (C, Kind.datatype) ∉ c.O.uses)
  | .objectIntersectionOf CEs => CEs ≠ [] ∧ GoodAll CEs
  | .objectUnionOf CEs => GoodAll CEs
  | .objectComplementOf CE => Good CE
  | .objectOneOf as => ∀ a ∈ as, IndOK c a
  | .objectSomeValuesFrom P CE => isObjProp c (valOPE c P) ∧ Good CE
  | .objectAllValuesFrom P CE => isObjProp c (valOPE c P) ∧ Good CE
  | .objectHasValue P a => isObjProp c (valOPE c P) ∧ IndOK c a
  | .objectMaxCardinality n P => isObjProp c (valOPE c P) ∧ n ≤ 1
  | .objectMaxCardinalityQ n P CE => isObjProp c (valOPE c P) ∧ n ≤ 1 ∧ Good CE
  | .dataSomeValuesFrom [P] DR => isDataProp c (valIRI c P) ∧ GoodDR DR
  | .dataAllValuesFrom [P] DR => isDataProp c (valIRI c P) ∧ GoodDR DR
  | .dataHasValue P lt => isDataProp c (valIRI c P) ∧ (c.D.value lt).isSome = true
  | .dataMaxCardinality n P => isDataProp c (valIRI c P) ∧ n ≤ 1
  | .dataMaxCardinalityQ n P DR => isDataProp c (valIRI c P) ∧ n ≤ 1 ∧ GoodDR DR
  | _ => False
def GoodAll : List ClassExpr → Prop
  | [] => True
  | CE :: CEs => Good CE ∧ GoodAll CEs
end

variable {c}

/-! ## List lemmas -/

theorem GoodAll_iff : ∀ {CEs : List ClassExpr}, GoodAll c CEs ↔ ∀ CE ∈ CEs, Good c CE
  | [] => by simp [GoodAll]
  | _ :: _ => by simp [GoodAll, GoodAll_iff]

theorem GoodDRAll_iff : ∀ {DRs : List DataRange}, GoodDRAll DRs ↔ ∀ DR ∈ DRs, GoodDR DR
  | [] => by simp [GoodDRAll]
  | _ :: _ => by simp [GoodDRAll, GoodDRAll_iff]

theorem cxAll_iff : ∀ {CEs : List ClassExpr} {x : E c}, cxAll c CEs x ↔ ∀ CE ∈ CEs, cx c CE x
  | [], _ => by simp [cxAll]
  | _ :: _, _ => by simp [cxAll, cxAll_iff]

theorem cxAny_iff : ∀ {CEs : List ClassExpr} {x : E c}, cxAny c CEs x ↔ ∃ CE ∈ CEs, cx c CE x
  | [], _ => by simp [cxAny]
  | _ :: _, _ => by simp [cxAny, cxAny_iff]

theorem dxAll_iff : ∀ {DRs : List DataRange} {x : E c}, dxAll c DRs x ↔ ∀ DR ∈ DRs, dx c DR x
  | [], _ => by simp [dxAll]
  | _ :: _, _ => by simp [dxAll, dxAll_iff]

theorem dxAny_iff : ∀ {DRs : List DataRange} {x : E c}, dxAny c DRs x ↔ ∃ DR ∈ DRs, dx c DR x
  | [], _ => by simp [dxAny]
  | _ :: _, _ => by simp [dxAny, dxAny_iff]

theorem isSubAll_iff : ∀ {CEs : List ClassExpr}, ClassExpr.isSubAll CEs = true ↔ ∀ CE ∈ CEs, CE.isSub = true
  | [] => by simp [ClassExpr.isSubAll]
  | _ :: _ => by simp [ClassExpr.isSubAll, isSubAll_iff]

theorem isSuperAll_iff : ∀ {CEs : List ClassExpr},
    ClassExpr.isSuperAll CEs = true ↔ ∀ CE ∈ CEs, CE.isSuper = true
  | [] => by simp [ClassExpr.isSuperAll]
  | _ :: _ => by simp [ClassExpr.isSuperAll, isSuperAll_iff]

theorem isEquivAll_iff : ∀ {CEs : List ClassExpr},
    ClassExpr.isEquivAll CEs = true ↔ ∀ CE ∈ CEs, CE.isEquiv = true
  | [] => by simp [ClassExpr.isEquivAll]
  | _ :: _ => by simp [ClassExpr.isEquivAll, isEquivAll_iff]

theorem wfAll_iff : ∀ {CEs : List ClassExpr}, ClassExpr.wfAll CEs = true ↔ ∀ CE ∈ CEs, CE.wf = true
  | [] => by simp [ClassExpr.wfAll]
  | _ :: _ => by simp [ClassExpr.wfAll, wfAll_iff]

theorem isRLAll_iff : ∀ {DRs : List DataRange}, DataRange.isRLAll DRs = true ↔ ∀ DR ∈ DRs, DR.isRL = true
  | [] => by simp [DataRange.isRLAll]
  | _ :: _ => by simp [DataRange.isRLAll, isRLAll_iff]

theorem drWfAll_iff : ∀ {DRs : List DataRange}, DataRange.wfAll DRs = true ↔ ∀ DR ∈ DRs, DR.wf = true
  | [] => by simp [DataRange.wfAll]
  | _ :: _ => by simp [DataRange.wfAll, drWfAll_iff]

/-! ## Properties against J -/

theorem isObjProp_valIRI {P : IRI} (h : isObjProp c (valIRI c P)) :
    valIRI c P = .ent P ∧ isObjPropI c P := by
  rcases valIRI_cases (c := c) P with hv | ⟨-, hv⟩ <;> rw [hv] at h ⊢
  · exact ⟨rfl, h⟩
  · exact absurd h id

theorem isDataProp_valIRI {P : IRI} (h : isDataProp c (valIRI c P)) :
    valIRI c P = .ent P ∧ isDataPropI c P := by
  rcases valIRI_cases (c := c) P with hv | ⟨-, hv⟩ <;> rw [hv] at h ⊢
  · exact ⟨rfl, h⟩
  · exact absurd h id

theorem ope_rel {P : OPE} (h : isObjProp c (valOPE c P)) (x y : Ob c) :
    pext c (valOPE c P) (.obj x) (.obj y) ↔ c.J.ope P x.1 y.1 := by
  cases P with
  | op P =>
    obtain ⟨hv, hP⟩ := isObjProp_valIRI h
    simp only [valOPE, hv, pext, pextI_obj hP.2, opRel, Interp.ope]
  | inv P =>
    have hP : isObjPropI c P := h
    simp only [valOPE, pext, pextI_obj hP.2, opRel, Interp.ope, hP, true_and]

theorem dp_rel {P : IRI} (h : isDataProp c (valIRI c P)) (x : Ob c) (d : c.J.Dat) :
    pext c (valIRI c P) (.obj x) (.dat d) ↔ c.J.dp P x.1 d := by
  obtain ⟨hv, hP⟩ := isDataProp_valIRI h
  simp only [hv, pext, pextI_data hP.2.1 hP.2.2, dpRel]

theorem dpRel_single (x : c.J.Obj) (P : IRI) (ys : List c.J.Dat) :
    c.J.dpRel x [P] ys ↔ ∃ y, ys = [y] ∧ c.J.dp P x y := by
  match ys with
  | [] => simp [Interp.dpRel]
  | [y] => simp [Interp.dpRel]
  | _ :: _ :: _ => simp [Interp.dpRel]

theorem atMost0 {α : Type} {S : α → Prop} (h : AtMost 0 S) (y : α) : ¬ S y := fun hy => by
  have := h [y] (by simp) (by simpa using hy); simp at this

theorem atMost1 {α : Type} {S : α → Prop} (h : AtMost 1 S) {y₁ y₂ : α} (h1 : S y₁) (h2 : S y₂) :
    y₁ = y₂ := by
  by_cases he : y₁ = y₂
  · exact he
  · have := h [y₁, y₂] (by simp [he]) (by simp [h1, h2]); simp at this

/-- `maxSem` from the Direct `AtMost`, for the object values of a property. -/
theorem maxSem_of {n : Nat} (hn : n ≤ 1) {S : E c → Prop} {S' : c.J.Obj → Prop}
    (hS : ∀ y, S y → ∃ z : Ob c, y = .obj z ∧ S' z.1) (h : AtMost n S') : maxSem c n S := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · intro y hy
    obtain ⟨z, -, hz⟩ := hS y hy
    exact atMost0 h _ hz
  · intro y₁ y₂ h1 h2
    obtain ⟨z₁, rfl, hz₁⟩ := hS _ h1
    obtain ⟨z₂, rfl, hz₂⟩ := hS _ h2
    have := atMost1 h hz₁ hz₂
    rw [Subtype.ext this]

/-- `maxSem` from the Direct `AtMost`, for data values. -/
theorem maxSem_of_dat {n : Nat} (hn : n ≤ 1) {S : E c → Prop} {S' : c.J.Dat → Prop}
    (hS : ∀ y, S y → ∃ d, y = .dat d ∧ S' d) (h : AtMost n S') : maxSem c n S := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · intro y hy
    obtain ⟨d, -, hd⟩ := hS y hy
    exact atMost0 h _ hd
  · intro y₁ y₂ h1 h2
    obtain ⟨d₁, rfl, hd₁⟩ := hS _ h1
    obtain ⟨d₂, rfl, hd₂⟩ := hS _ h2
    rw [atMost1 h hd₁ hd₂]

/-! ## Data ranges -/

theorem goodDR_isRL : ∀ {DR : DataRange}, GoodDR DR → DR.isRL = true
  | .datatype DT, h => by simp only [DataRange.isRL, List.contains_iff_mem]; exact h
  | .intersectionOf DRs, ⟨_, h⟩ => by
    simp only [DataRange.isRL]
    exact isRLAll_iff.2 fun DR hDR => goodDR_isRL (GoodDRAll_iff.1 h DR hDR)

theorem dx_dat : ∀ {DR : DataRange}, GoodDR DR → ∀ {x : E c}, dx c DR x → isDat c x
  | .datatype DT, h, x, hx => by
    obtain ⟨hr, -, hT, -⟩ := rl_dt_reserved DT h
    cases x with
    | dat => trivial
    | obj o =>
      simp only [dx, cext1Ent] at hx
      rcases hx.1 with h1 | h1
      · exact absurd h1 hT
      · rw [hr] at h1; cases h1.1
    | _ => exact absurd hx id
  | .intersectionOf DRs, ⟨hne, h⟩, x, hx => by
    match DRs, hne, h, hx with
    | DR :: _, _, h, hx => exact dx_dat (GoodDRAll_iff.1 h DR (by simp)) (dxAll_iff.1 hx DR (by simp))

/-- An RL data range reads as its Direct extension. -/
theorem dx_iff : ∀ {DR : DataRange}, GoodDR DR → ∀ d, dx c DR (.dat d) ↔ DR.ext c.J [d]
  | .datatype DT, h, d => by
    obtain ⟨hr, -, hT, hN⟩ := rl_dt_reserved DT h
    simp [dx, cext1Ent, DataRange.ext, hT, hN, hr]
  | .intersectionOf DRs, ⟨_, h⟩, d => by
    simp only [dx, DataRange.ext, dxAll_iff, DataRange.extAll_iff]
    exact forall₂_congr fun DR hDR => dx_iff (GoodDRAll_iff.1 h DR hDR) d

/-! ## Class expressions -/

theorem good_nonMeta : ∀ {CE : ClassExpr}, Good c CE → nonMetaCE CE
  | .cls C, h => by
    simp only [nonMetaCE]
    rcases h with rfl | rfl | ⟨hr, -⟩
    · rfl
    · rfl
    · cases C <;> simp_all [IRI.isReserved]
  | .objectIntersectionOf _, _ | .objectUnionOf _, _ | .objectComplementOf _, _
  | .objectOneOf _, _ | .objectSomeValuesFrom _ _, _ | .objectAllValuesFrom _ _, _
  | .objectHasValue _ _, _ | .objectHasSelf _, _ | .objectMinCardinality _ _, _
  | .objectMaxCardinality _ _, _ | .objectExactCardinality _ _, _
  | .objectMinCardinalityQ _ _ _, _ | .objectMaxCardinalityQ _ _ _, _
  | .objectExactCardinalityQ _ _ _, _ | .dataSomeValuesFrom _ _, _ | .dataAllValuesFrom _ _, _
  | .dataHasValue _ _, _ | .dataMinCardinality _ _, _ | .dataMaxCardinality _ _, _
  | .dataExactCardinality _ _, _ | .dataMinCardinalityQ _ _ _, _
  | .dataMaxCardinalityQ _ _ _, _ | .dataExactCardinalityQ _ _ _, _ => trivial

theorem typ_good {CE : ClassExpr} (h : Good c CE) (x : E c) : typ c x (valCE c CE) ↔ cx c CE x :=
  typ_valCE (good_nonMeta h) x

theorem nonMeta_valCE {CE : ClassExpr} (h : Good c CE) : nonMeta c (valCE c CE) := by
  cases CE with
  | cls C =>
    have hm : mk C = .none := good_nonMeta h
    simp only [valCE]
    rcases valIRI_cases (c := c) C with hv | ⟨-, hv⟩ <;> rw [hv]
    · intro i hi; cases hi; exact hm
    · intro i hi; cases hi
  | _ => intro i hi; cases hi

theorem nonMeta_valDR {DR : DataRange} (h : GoodDR DR) : nonMeta c (valDR c DR) := by
  cases DR with
  | datatype DT =>
    obtain ⟨hr, hm, -⟩ := rl_dt_reserved DT h
    simp only [valDR, valIRI_res hr]
    intro i hi; cases hi; exact hm
  | _ => intro i hi; cases hi

theorem typ_goodDR {DR : DataRange} (h : GoodDR DR) (x : E c) : typ c x (valDR c DR) ↔ dx c DR x :=
  typ_valDR (goodDR_isRL h) x

theorem good_cls_obj {C : IRI} (h : Good c (.cls C)) {x : E c} (hx : cext1Ent c C x) :
    ∃ o, x = .obj o ∧ c.J.cls C o.1 := by
  cases x with
  | obj o => exact ⟨o, rfl, hx.2⟩
  | dat d =>
    exfalso
    obtain ⟨hT, hN, hr, -⟩ := hx
    rcases h with rfl | rfl | ⟨hr', -, hd⟩
    · exact hT rfl
    · exact hN rfl
    · rcases hr with hr | hr
      · rw [hr'] at hr; cases hr
      · exact hd hr
  | _ => exact absurd hx id

mutual
theorem good_obj : ∀ {CE : ClassExpr}, Good c CE → ∀ {x : E c}, cx c CE x → isObj c x
  | .cls C, h, x, hx => by
    obtain ⟨o, rfl, -⟩ := good_cls_obj h hx; trivial
  | .objectIntersectionOf [], ⟨hne, _⟩, _, _ => absurd rfl hne
  | .objectIntersectionOf (_ :: _), ⟨_, h, _⟩, _, hx => good_obj h hx.1
  | .objectUnionOf _, h, _, hx => goodAny_obj h hx
  | .objectComplementOf _, _, _, hx => hx.1
  | .objectOneOf as, h, x, hx => by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨_, he⟩ := h a ha
    rw [he]; trivial
  | .objectSomeValuesFrom _ _, h, _, hx => by
    obtain ⟨y, hy, -⟩ := hx; exact pext_subj (Or.inl h.1) hy
  | .objectAllValuesFrom _ _, _, _, hx => hx.1
  | .objectHasValue _ _, h, _, hx => pext_subj (Or.inl h.1) hx
  | .objectMaxCardinality _ _, _, _, hx => hx.1
  | .objectMaxCardinalityQ _ _ _, _, _, hx => hx.1
  | .dataSomeValuesFrom [_] _, h, _, hx => by
    obtain ⟨y, hy, -⟩ := hx; exact pext_subj (Or.inr h.1) hy
  | .dataAllValuesFrom [_] _, _, _, hx => hx.1
  | .dataHasValue _ _, h, _, hx => pext_subj (Or.inr h.1) hx
  | .dataMaxCardinality _ _, _, _, hx => hx.1
  | .dataMaxCardinalityQ _ _ _, _, _, hx => hx.1
theorem goodAny_obj : ∀ {CEs : List ClassExpr}, GoodAll c CEs → ∀ {x : E c}, cxAny c CEs x → isObj c x
  | [], _, _, hx => hx.elim
  | _ :: _, ⟨h1, h2⟩, _, hx => hx.elim (good_obj h1) (goodAny_obj h2)
end

theorem IndOK.eq {a : Individual} (h : IndOK c a) : ∃ hk, valInd c a = .obj ⟨c.J.ind a, hk⟩ := h

theorem ext1_good {CE : ClassExpr} (h : Good c CE) (x : E c) : ext1 c (valCE c CE) x ↔ cx c CE x :=
  (typ_of_nonMeta (nonMeta_valCE h) x).symm.trans (typ_good h x)

theorem ext1_goodDR {DR : DataRange} (h : GoodDR DR) (x : E c) :
    ext1 c (valDR c DR) x ↔ dx c DR x :=
  (typ_of_nonMeta (nonMeta_valDR h) x).symm.trans (typ_goodDR h x)

-- Subclass expressions: `cx` lies inside the Direct extension.
mutual
theorem sub_ok : ∀ {CE : ClassExpr}, Good c CE → (CE.isSub = true ∨ CE.isThing = true) →
    ∀ {x : E c}, cx c CE x → ∃ o : Ob c, x = .obj o ∧ CE.ext c.J o.1
  | .cls C, h, _, x, hx => good_cls_obj h hx
  | .objectIntersectionOf [], ⟨hne, _⟩, _, _, _ => absurd rfl hne
  | .objectIntersectionOf (CE :: CEs), ⟨_, h1, h2⟩, hs, x, hx => by
    simp only [ClassExpr.isSub, ClassExpr.isSubAll, Bool.and_eq_true, ClassExpr.isThing,
      Bool.false_eq_true, or_false] at hs
    obtain ⟨o, rfl, ho⟩ := sub_ok h1 (Or.inl hs.1) hx.1
    refine ⟨o, rfl, ho, ?_⟩
    exact subAll_ok h2 hs.2 o hx.2
  | .objectUnionOf CEs, h, hs, x, hx => by
    simp only [ClassExpr.isSub, ClassExpr.isThing, Bool.false_eq_true, or_false] at hs
    exact subAny_ok h hs hx
  | .objectOneOf as, h, _, x, hx => by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨hk, he⟩ := h a ha
    exact ⟨_, he, a, ha, rfl⟩
  | .objectSomeValuesFrom P CE, ⟨hP, h⟩, hs, x, hx => by
    simp only [ClassExpr.isSub, Bool.or_eq_true, ClassExpr.isThing, Bool.false_eq_true,
      or_false] at hs
    obtain ⟨y, hy, hcy⟩ := hx
    obtain ⟨a, b, rfl, rfl⟩ := pext_obj hP hy
    obtain ⟨b', hb, hb'⟩ := sub_ok h (Or.comm.1 hs) hcy
    cases hb
    exact ⟨a, rfl, b.1, (ope_rel hP a b).1 hy, hb'⟩
  | .objectHasValue P a, ⟨hP, ha⟩, _, x, hx => by
    obtain ⟨hk, he⟩ := ha
    simp only [cx, he] at hx
    obtain ⟨o, b, rfl, hb⟩ := pext_obj hP hx
    cases hb
    exact ⟨o, rfl, (ope_rel hP o ⟨_, hk⟩).1 hx⟩
  | .dataSomeValuesFrom [P] DR, ⟨hP, h⟩, _, x, hx => by
    obtain ⟨y, hy, hdy⟩ := hx
    obtain ⟨o, d, rfl, rfl⟩ := pext_data hP hy
    exact ⟨o, rfl, [d], (dpRel_single _ _ _).2 ⟨d, rfl, (dp_rel hP o d).1 hy⟩, (dx_iff h d).1 hdy⟩
  | .dataHasValue P lt, ⟨hP, hv⟩, _, x, hx => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
    simp only [cx, litVal_of_value hv] at hx
    obtain ⟨o, d, rfl, hd⟩ := pext_data hP hx
    cases hd
    exact ⟨o, rfl, (dp_rel hP o _).1 hx⟩
  | .objectComplementOf _, _, hs, _, _ | .objectAllValuesFrom _ _, _, hs, _, _
  | .objectMaxCardinality _ _, _, hs, _, _ | .objectMaxCardinalityQ _ _ _, _, hs, _, _
  | .dataAllValuesFrom _ _, _, hs, _, _ | .dataMaxCardinality _ _, _, hs, _, _
  | .dataMaxCardinalityQ _ _ _, _, hs, _, _ => by simp [ClassExpr.isSub, ClassExpr.isThing] at hs
theorem subAll_ok : ∀ {CEs : List ClassExpr}, GoodAll c CEs → ClassExpr.isSubAll CEs = true →
    ∀ (o : Ob c), cxAll c CEs (.obj o) → ClassExpr.extAll c.J CEs o.1
  | [], _, _, _, _ => trivial
  | _ :: _, ⟨h1, h2⟩, hs, o, hx => by
    simp only [ClassExpr.isSubAll, Bool.and_eq_true] at hs
    obtain ⟨o', ho', hext⟩ := sub_ok h1 (Or.inl hs.1) hx.1
    cases ho'
    exact ⟨hext, subAll_ok h2 hs.2 o hx.2⟩
theorem subAny_ok : ∀ {CEs : List ClassExpr}, GoodAll c CEs → ClassExpr.isSubAll CEs = true →
    ∀ {x : E c}, cxAny c CEs x → ∃ o : Ob c, x = .obj o ∧ ClassExpr.extAny c.J CEs o.1
  | [], _, _, _, hx => hx.elim
  | _ :: _, ⟨h1, h2⟩, hs, x, hx => by
    simp only [ClassExpr.isSubAll, Bool.and_eq_true] at hs
    rcases hx with hx | hx
    · obtain ⟨o, rfl, ho⟩ := sub_ok h1 (Or.inl hs.1) hx
      exact ⟨o, rfl, Or.inl ho⟩
    · obtain ⟨o, rfl, ho⟩ := subAny_ok h2 hs.2 hx
      exact ⟨o, rfl, Or.inr ho⟩
end

-- Superclass expressions: the Direct extension on kept objects lies inside `cx`.
mutual
theorem sup_ok : ∀ {CE : ClassExpr}, Good c CE → CE.isSuper = true →
    ∀ (o : Ob c), CE.ext c.J o.1 → cx c CE (.obj o)
  | .cls C, h, _, o, ho => by
    refine ⟨?_, ho⟩
    rcases h with rfl | rfl | ⟨hr, hc, -⟩
    · exact Or.inl rfl
    · exact absurd ho (c.J.cls_nothing _)
    · exact Or.inr ⟨hr, hc⟩
  | .objectIntersectionOf CEs, ⟨_, h⟩, hs, o, ho => by
    simp only [ClassExpr.isSuper] at hs
    exact supAll_ok h hs o ho
  | .objectComplementOf CE, h, hs, o, ho => by
    simp only [ClassExpr.isSuper] at hs
    refine ⟨trivial, fun hc => ?_⟩
    obtain ⟨o', ho', hext⟩ := sub_ok (CE := CE) h (Or.inl hs) hc
    cases ho'
    exact ho hext
  | .objectAllValuesFrom P CE, ⟨hP, h⟩, hs, o, ho => by
    simp only [ClassExpr.isSuper] at hs
    refine ⟨trivial, fun y hy => ?_⟩
    obtain ⟨-, b, -, rfl⟩ := pext_obj hP hy
    exact sup_ok h hs b (ho _ ((ope_rel hP o b).1 hy))
  | .objectHasValue P a, ⟨hP, ha⟩, _, o, ho => by
    obtain ⟨hk, he⟩ := ha
    simp only [cx, he]
    exact (ope_rel hP o ⟨_, hk⟩).2 ho
  | .objectMaxCardinality n P, ⟨hP, hn⟩, _, o, ho => by
    refine ⟨trivial, maxSem_of hn (S' := fun y => c.J.ope P o.1 y) (fun y hy => ?_) ho⟩
    obtain ⟨-, b, -, rfl⟩ := pext_obj hP hy
    exact ⟨b, rfl, (ope_rel hP o b).1 hy⟩
  | .objectMaxCardinalityQ n P CE, ⟨hP, hn, h⟩, hs, o, ho => by
    simp only [ClassExpr.isSuper, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
    refine ⟨trivial, maxSem_of hn (S' := fun y => c.J.ope P o.1 y ∧ CE.ext c.J y)
      (fun y hy => ?_) ho⟩
    obtain ⟨-, b, -, rfl⟩ := pext_obj hP hy.1
    obtain ⟨b', hb, hext⟩ := sub_ok h hs.2 hy.2
    cases hb
    exact ⟨b, rfl, (ope_rel hP o b).1 hy.1, hext⟩
  | .dataAllValuesFrom [P] DR, ⟨hP, h⟩, _, o, ho => by
    refine ⟨trivial, fun y hy => ?_⟩
    obtain ⟨-, d, -, rfl⟩ := pext_data hP hy
    exact (dx_iff h d).2 (ho [d] ((dpRel_single _ _ _).2 ⟨d, rfl, (dp_rel hP o d).1 hy⟩))
  | .dataHasValue P lt, ⟨hP, hv⟩, _, o, ho => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
    simp only [cx, litVal_of_value hv]
    exact (dp_rel hP o _).2 ho
  | .dataMaxCardinality n P, ⟨hP, hn⟩, _, o, ho => by
    refine ⟨trivial, maxSem_of_dat hn (S' := fun y => c.J.dp P o.1 y) (fun y hy => ?_) ho⟩
    obtain ⟨-, d, -, rfl⟩ := pext_data hP hy
    exact ⟨d, rfl, (dp_rel hP o d).1 hy⟩
  | .dataMaxCardinalityQ n P DR, ⟨hP, hn, h⟩, _, o, ho => by
    refine ⟨trivial, maxSem_of_dat hn (S' := fun y => c.J.dp P o.1 y ∧ DR.ext c.J [y])
      (fun y hy => ?_) ho⟩
    obtain ⟨-, d, -, rfl⟩ := pext_data hP hy.1
    exact ⟨d, rfl, (dp_rel hP o d).1 hy.1, (dx_iff h d).1 hy.2⟩
  | .objectUnionOf _, _, hs, _, _ | .objectOneOf _, _, hs, _, _
  | .objectSomeValuesFrom _ _, _, hs, _, _ | .dataSomeValuesFrom _ _, _, hs, _, _ => by
    simp [ClassExpr.isSuper] at hs
theorem supAll_ok : ∀ {CEs : List ClassExpr}, GoodAll c CEs → ClassExpr.isSuperAll CEs = true →
    ∀ (o : Ob c), ClassExpr.extAll c.J CEs o.1 → cxAll c CEs (.obj o)
  | [], _, _, _, _ => trivial
  | _ :: _, ⟨h1, h2⟩, hs, o, ho => by
    simp only [ClassExpr.isSuperAll, Bool.and_eq_true] at hs
    exact ⟨sup_ok h1 hs.1 o ho.1, supAll_ok h2 hs.2 o ho.2⟩
end

mutual
theorem equiv_subsup : ∀ {CE : ClassExpr}, CE.isEquiv = true → CE.isSub = true ∧ CE.isSuper = true
  | .cls C, h => by simp_all [ClassExpr.isEquiv, ClassExpr.isSub, ClassExpr.isSuper]
  | .objectIntersectionOf CEs, h => by
    simp only [ClassExpr.isEquiv] at h
    simp only [ClassExpr.isSub, ClassExpr.isSuper]
    exact equivAll_subsup h
  | .objectHasValue _ _, _ => ⟨rfl, rfl⟩
  | .dataHasValue _ _, _ => ⟨rfl, rfl⟩
  | .objectUnionOf _, h | .objectComplementOf _, h | .objectOneOf _, h
  | .objectSomeValuesFrom _ _, h | .objectAllValuesFrom _ _, h | .objectHasSelf _, h
  | .objectMinCardinality _ _, h | .objectMaxCardinality _ _, h | .objectExactCardinality _ _, h
  | .objectMinCardinalityQ _ _ _, h | .objectMaxCardinalityQ _ _ _, h
  | .objectExactCardinalityQ _ _ _, h | .dataSomeValuesFrom _ _, h | .dataAllValuesFrom _ _, h
  | .dataMinCardinality _ _, h | .dataMaxCardinality _ _, h | .dataExactCardinality _ _, h
  | .dataMinCardinalityQ _ _ _, h | .dataMaxCardinalityQ _ _ _, h
  | .dataExactCardinalityQ _ _ _, h => by simp [ClassExpr.isEquiv] at h
theorem equivAll_subsup : ∀ {CEs : List ClassExpr}, ClassExpr.isEquivAll CEs = true →
    ClassExpr.isSubAll CEs = true ∧ ClassExpr.isSuperAll CEs = true
  | [], _ => ⟨rfl, rfl⟩
  | _ :: _, h => by
    simp only [ClassExpr.isEquivAll, Bool.and_eq_true] at h
    have h1 := equiv_subsup h.1
    have h2 := equivAll_subsup h.2
    simp [ClassExpr.isSubAll, ClassExpr.isSuperAll, h1, h2]
end

/-! ## Good class expressions of O1 -/

/-- The hypotheses on O1 that the structure uses: no punning, reserved IRIs
only as built-in entities, no top or bottom property (OWL 2 RL), and
literals with values. -/
structure OHyp (c : Ctx) : Prop where
  pun : c.O.NoPunning
  res : c.O.ReservedOK
  rlp : ∀ u ∈ c.O.uses, (u.2 = .objectProperty ∨ u.2 = .dataProperty) → u.1 ∉ rlExcludedProperties
  vlt : ∀ lt ∈ c.O.lits, c.D.InVLT lt = true

theorem builtin_cls {C : IRI} (h : (C, Kind.cls) ∈ builtinDecls) : C = V.owlThing ∨ C = V.owlNothing := by
  simpa [builtinDecls] using h

theorem builtin_op {P : IRI} (h : (P, Kind.objectProperty) ∈ builtinDecls) : P ∈ rlExcludedProperties := by
  simp [builtinDecls] at h; rcases h with rfl | rfl <;> simp [rlExcludedProperties]

theorem builtin_dp {P : IRI} (h : (P, Kind.dataProperty) ∈ builtinDecls) : P ∈ rlExcludedProperties := by
  simp [builtinDecls] at h; rcases h with rfl | rfl <;> simp [rlExcludedProperties]

theorem builtin_ind {a : IRI} : (a, Kind.individual) ∉ builtinDecls := by
  simp [builtinDecls]

theorem builtin_ap {P : IRI} (h : (P, Kind.annotationProperty) ∈ builtinDecls) :
    P ∈ builtinAnnotationProperties := by
  simpa [builtinDecls] using h

theorem builtin_dt {P : IRI} (h : (P, Kind.datatype) ∈ builtinDecls) :
    P = V.rdfsLiteral ∨ P ∈ owl2DatatypeMapIRIs := by
  simpa [builtinDecls] using h

theorem not_reserved_of {i : IRI} {k : Kind} (hb : (i, k) ∉ builtinDecls) (h : OHyp c)
    (hu : (i, k) ∈ c.O.uses) : i.isReserved = false := by
  cases hr : i.isReserved
  · rfl
  · exact absurd (h.res _ hu hr) hb

theorem valIRI_of_use {i : IRI} {k : Kind} (hu : (i, k) ∈ c.O.uses)
    (hk : k ≠ .individual) : valIRI c i = .ent i := by
  unfold valIRI
  rw [if_neg]
  simp only [indName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, not_and]
  intro _ hall
  rcases hall _ hu with h1 | h1
  · exact h1 rfl
  · exact hk h1

theorem cls_good (h : OHyp c) {C : IRI} (hu : (C, Kind.cls) ∈ c.O.uses) : Good c (.cls C) := by
  cases hr : C.isReserved
  · exact Or.inr (Or.inr ⟨hr, hu, fun hd => by cases h.pun.unique hu hd⟩)
  · rcases builtin_cls (h.res _ hu hr) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem ope_good (h : OHyp c) {P : OPE} (hu : (P.name, Kind.objectProperty) ∈ c.O.uses) :
    isObjProp c (valOPE c P) := by
  have hr : P.name.isReserved = false := by
    cases hr : P.name.isReserved
    · rfl
    · exact absurd (builtin_op (h.res _ hu hr)) (h.rlp _ hu (Or.inl rfl))
  cases P with
  | op P =>
    simp only [OPE.name] at hu hr
    simp only [valOPE, valIRI_of_use hu (by decide)]
    exact ⟨hr, hu⟩
  | inv P => exact ⟨hr, hu⟩

theorem dp_good (h : OHyp c) {P : IRI} (hu : (P, Kind.dataProperty) ∈ c.O.uses) :
    isDataProp c (valIRI c P) := by
  have hr : P.isReserved = false := by
    cases hr : P.isReserved
    · rfl
    · exact absurd (builtin_dp (h.res _ hu hr)) (h.rlp _ hu (Or.inr rfl))
  rw [valIRI_of_use hu (by decide)]
  exact ⟨hr, fun ho => absurd (h.pun.unique hu ho) (by decide), hu⟩

theorem ind_good (h : OHyp c) {a : IRI} (hu : (a, Kind.individual) ∈ c.O.uses) :
    IndOK c (.named a) := by
  have hr := not_reserved_of builtin_ind h hu
  have hi : indName c a = true := by
    simp only [indName, hr, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq]
    intro u hu'
    by_cases he : u.1 = a
    · right
      have : (a, u.2) ∈ c.O.uses := by rw [← he]; exact hu'
      exact (h.pun.unique hu this).symm
    · exact Or.inl he
  exact ⟨c.keep_named a, by simp [valInd, valIRI, hi]⟩

theorem arity_rl : ∀ {DR : DataRange}, DR.isRL = true → DR.arity = 1
  | .datatype _, _ => rfl
  | .intersectionOf [], _ => rfl
  | .intersectionOf (DR :: DRs), h => by
    simp only [DataRange.isRL, DataRange.isRLAll, Bool.and_eq_true] at h
    simp only [DataRange.arity]
    exact arity_rl h.1

mutual
theorem dr_good : ∀ {DR : DataRange}, DR.isRL = true → DR.wf = true → GoodDR DR
  | .datatype DT, h, _ => by simp only [DataRange.isRL, List.contains_iff_mem] at h; exact h
  | .intersectionOf DRs, h, hw => by
    simp only [DataRange.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨fun he => by rw [he] at hw; simp at hw, drAll_good h hw.1.2⟩
  | .unionOf _, h, _ | .complementOf _, h, _ | .oneOf _, h, _ | .datatypeRestriction _ _, h, _ => by
    simp [DataRange.isRL] at h
theorem drAll_good : ∀ {DRs : List DataRange}, DataRange.isRLAll DRs = true →
    DataRange.wfAll DRs = true → GoodDRAll DRs
  | [], _, _ => trivial
  | _ :: _, h, hw => by
    simp only [DataRange.isRLAll, DataRange.wfAll, Bool.and_eq_true] at h hw
    exact ⟨dr_good h.1 hw.1, drAll_good h.2 hw.2⟩
end

theorem isThing_eq {CE : ClassExpr} (h : CE.isThing = true) : CE = .cls V.owlThing := by
  cases CE with
  | cls C => simp only [ClassExpr.isThing, beq_iff_eq] at h; rw [h]
  | _ => simp [ClassExpr.isThing] at h

/-- The conditions a class expression of O1 meets: its entity uses, literals
and anonymous individuals are those of O1. -/
def InO (CE : ClassExpr) : Prop :=
  (∀ u ∈ CE.uses, u ∈ c.O.uses) ∧ (∀ lt ∈ CE.lits, lt ∈ c.O.lits) ∧ CE.anons = []

def InOL (CEs : List ClassExpr) : Prop :=
  (∀ u ∈ ClassExpr.usesL CEs, u ∈ c.O.uses) ∧ (∀ lt ∈ ClassExpr.litsL CEs, lt ∈ c.O.lits) ∧
    ClassExpr.anonsL CEs = []

theorem InOL.head {CE : ClassExpr} {CEs : List ClassExpr} (h : InOL (c := c) (CE :: CEs)) :
    InO (c := c) CE := by
  obtain ⟨hu, hl, ha⟩ := h
  simp only [ClassExpr.usesL, ClassExpr.litsL, ClassExpr.anonsL, List.mem_append,
    List.append_eq_nil_iff] at hu hl ha
  exact ⟨fun u h => hu u (Or.inl h), fun u h => hl u (Or.inl h), ha.1⟩

theorem InOL.tail {CE : ClassExpr} {CEs : List ClassExpr} (h : InOL (c := c) (CE :: CEs)) :
    InOL (c := c) CEs := by
  obtain ⟨hu, hl, ha⟩ := h
  simp only [ClassExpr.usesL, ClassExpr.litsL, ClassExpr.anonsL, List.mem_append,
    List.append_eq_nil_iff] at hu hl ha
  exact ⟨fun u h => hu u (Or.inr h), fun u h => hl u (Or.inr h), ha.2⟩

theorem oneOf_good (h : OHyp c) {as : List Individual} (hi : InO (c := c) (.objectOneOf as)) :
    Good c (.objectOneOf as) := by
  intro a ha
  obtain ⟨hu, -, han⟩ := hi
  cases a with
  | named i =>
    exact ind_good h (hu _ (by
      simp only [ClassExpr.uses, List.mem_flatMap]; exact ⟨_, ha, by simp [Individual.uses]⟩))
  | anon x =>
    exfalso
    simp only [ClassExpr.anons, List.flatMap_eq_nil_iff] at han
    have := han _ ha; simp [Individual.anons] at this

theorem hv_good (h : OHyp c) {P : OPE} {a : Individual}
    (hi : InO (c := c) (.objectHasValue P a)) : Good c (.objectHasValue P a) := by
  obtain ⟨hu, -, han⟩ := hi
  refine ⟨ope_good h (hu _ (by simp [ClassExpr.uses, OPE.uses])), ?_⟩
  cases a with
  | named i => exact ind_good h (hu _ (by simp [ClassExpr.uses, Individual.uses]))
  | anon x => simp [ClassExpr.anons, Individual.anons] at han

theorem dhv_good (h : OHyp c) {P : IRI} {lt : Literal}
    (hi : InO (c := c) (.dataHasValue P lt)) : Good c (.dataHasValue P lt) := by
  obtain ⟨hu, hl, -⟩ := hi
  exact ⟨dp_good h (hu _ (by simp [ClassExpr.uses])),
    h.vlt _ (hl _ (by simp [ClassExpr.lits]))⟩

theorem single_of_wf {Ps : List IRI} {DR : DataRange} (hs : DR.isRL = true)
    (hw : (decide (1 ≤ Ps.length) && Ps.length == DR.arity && DR.wf) = true) :
    ∃ P, Ps = [P] ∧ DR.wf = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  rw [arity_rl hs] at hw
  match Ps, hw with
  | [P], hw => exact ⟨P, rfl, hw.2⟩

mutual
theorem good_sub (h : OHyp c) : ∀ {CE : ClassExpr}, CE.isSub = true → CE.wf = true →
    InO (c := c) CE → Good c CE
  | .cls C, _, _, hi => cls_good h (hi.1 _ (by simp [ClassExpr.uses]))
  | .objectIntersectionOf CEs, hs, hw, hi => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨fun he => by rw [he] at hw; simp at hw, good_subAll h hs hw.2 hi⟩
  | .objectUnionOf CEs, hs, hw, hi => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact good_subAll h hs hw.2 hi
  | .objectOneOf _, _, _, hi => oneOf_good h hi
  | .objectSomeValuesFrom P CE, hs, hw, hi => by
    obtain ⟨hu, hl, ha⟩ := hi
    simp only [ClassExpr.isSub, Bool.or_eq_true] at hs
    simp only [ClassExpr.wf] at hw
    refine ⟨ope_good h (hu _ (by simp [ClassExpr.uses, OPE.uses])), ?_⟩
    rcases hs with hs | hs
    · rw [isThing_eq hs]; exact Or.inl rfl
    · exact good_sub h hs hw ⟨fun u hu' => hu u (by simp [ClassExpr.uses, hu']),
        fun lt hl' => hl lt (by simpa [ClassExpr.lits] using hl'), by simpa [ClassExpr.anons] using ha⟩
  | .objectHasValue _ _, _, _, hi => hv_good h hi
  | .dataSomeValuesFrom Ps DR, hs, hw, hi => by
    simp only [ClassExpr.isSub] at hs
    simp only [ClassExpr.wf] at hw
    obtain ⟨P, rfl, hw'⟩ := single_of_wf hs hw
    exact ⟨dp_good h (hi.1 _ (by simp [ClassExpr.uses])), dr_good hs hw'⟩
  | .dataHasValue _ _, _, _, hi => dhv_good h hi
  | .objectComplementOf _, hs, _, _ | .objectAllValuesFrom _ _, hs, _, _
  | .objectHasSelf _, hs, _, _ | .objectMinCardinality _ _, hs, _, _
  | .objectMaxCardinality _ _, hs, _, _ | .objectExactCardinality _ _, hs, _, _
  | .objectMinCardinalityQ _ _ _, hs, _, _ | .objectMaxCardinalityQ _ _ _, hs, _, _
  | .objectExactCardinalityQ _ _ _, hs, _, _ | .dataAllValuesFrom _ _, hs, _, _
  | .dataMinCardinality _ _, hs, _, _ | .dataMaxCardinality _ _, hs, _, _
  | .dataExactCardinality _ _, hs, _, _ | .dataMinCardinalityQ _ _ _, hs, _, _
  | .dataMaxCardinalityQ _ _ _, hs, _, _ | .dataExactCardinalityQ _ _ _, hs, _, _ => by
    simp [ClassExpr.isSub] at hs
theorem good_subAll (h : OHyp c) : ∀ {CEs : List ClassExpr}, ClassExpr.isSubAll CEs = true →
    ClassExpr.wfAll CEs = true → InOL (c := c) CEs → GoodAll c CEs
  | [], _, _, _ => trivial
  | _ :: _, hs, hw, hi => by
    simp only [ClassExpr.isSubAll, ClassExpr.wfAll, Bool.and_eq_true] at hs hw
    exact ⟨good_sub h hs.1 hw.1 hi.head, good_subAll h hs.2 hw.2 hi.tail⟩
end

theorem filler_good (h : OHyp c) {CE : ClassExpr} (hs : (CE.isSub || CE.isThing) = true)
    (hw : CE.wf = true) (hi : InO (c := c) CE) : Good c CE := by
  simp only [Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · exact good_sub h hs hw hi
  · rw [isThing_eq hs]; exact Or.inl rfl

theorem InO.sub2 {P : OPE} {CE : ClassExpr} {mk' : OPE → ClassExpr → ClassExpr}
    (huse : ∀ u, u ∈ CE.uses → u ∈ (mk' P CE).uses) (hlit : ∀ lt, lt ∈ CE.lits → lt ∈ (mk' P CE).lits)
    (han : (mk' P CE).anons = CE.anons) (hi : InO (c := c) (mk' P CE)) : InO (c := c) CE :=
  ⟨fun u hu => hi.1 u (huse u hu), fun lt hl => hi.2.1 lt (hlit lt hl), by rw [← han]; exact hi.2.2⟩

mutual
theorem good_super (h : OHyp c) : ∀ {CE : ClassExpr}, CE.isSuper = true → CE.wf = true →
    InO (c := c) CE → Good c CE
  | .cls C, _, _, hi => cls_good h (hi.1 _ (by simp [ClassExpr.uses]))
  | .objectIntersectionOf CEs, hs, hw, hi => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨fun he => by rw [he] at hw; simp at hw, good_superAll h hs hw.2 hi⟩
  | .objectComplementOf CE, hs, hw, hi => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf] at hw
    exact good_sub (CE := CE) h hs hw ⟨fun u hu => hi.1 u (by simpa [ClassExpr.uses] using hu),
      fun lt hl => hi.2.1 lt (by simpa [ClassExpr.lits] using hl), by simpa [ClassExpr.anons] using hi.2.2⟩
  | .objectAllValuesFrom P CE, hs, hw, hi => by
    obtain ⟨hu, hl, ha⟩ := hi
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf] at hw
    exact ⟨ope_good h (hu _ (by simp [ClassExpr.uses, OPE.uses])),
      good_super h hs hw ⟨fun u hu' => hu u (by simp [ClassExpr.uses, hu']),
        fun lt hl' => hl lt (by simpa [ClassExpr.lits] using hl'), by simpa [ClassExpr.anons] using ha⟩⟩
  | .objectHasValue _ _, _, _, hi => hv_good h hi
  | .objectMaxCardinality n P, hs, _, hi => by
    simp only [ClassExpr.isSuper, decide_eq_true_eq] at hs
    exact ⟨ope_good h (hi.1 _ (by simp [ClassExpr.uses, OPE.uses])), hs⟩
  | .objectMaxCardinalityQ n P CE, hs, hw, hi => by
    obtain ⟨hu, hl, ha⟩ := hi
    simp only [ClassExpr.isSuper, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [ClassExpr.wf] at hw
    exact ⟨ope_good h (hu _ (by simp [ClassExpr.uses, OPE.uses])), hs.1,
      filler_good h hs.2 hw ⟨fun u hu' => hu u (by simp [ClassExpr.uses, hu']),
        fun lt hl' => hl lt (by simpa [ClassExpr.lits] using hl'), by simpa [ClassExpr.anons] using ha⟩⟩
  | .dataAllValuesFrom Ps DR, hs, hw, hi => by
    simp only [ClassExpr.isSuper] at hs
    simp only [ClassExpr.wf] at hw
    obtain ⟨P, rfl, hw'⟩ := single_of_wf hs hw
    exact ⟨dp_good h (hi.1 _ (by simp [ClassExpr.uses])), dr_good hs hw'⟩
  | .dataHasValue _ _, _, _, hi => dhv_good h hi
  | .dataMaxCardinality n P, hs, _, hi => by
    simp only [ClassExpr.isSuper, decide_eq_true_eq] at hs
    exact ⟨dp_good h (hi.1 _ (by simp [ClassExpr.uses])), hs⟩
  | .dataMaxCardinalityQ n P DR, hs, hw, hi => by
    simp only [ClassExpr.isSuper, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [ClassExpr.wf, Bool.and_eq_true, beq_iff_eq] at hw
    exact ⟨dp_good h (hi.1 _ (by simp [ClassExpr.uses])), hs.1, dr_good hs.2 hw.2⟩
  | .objectUnionOf _, hs, _, _ | .objectOneOf _, hs, _, _ | .objectSomeValuesFrom _ _, hs, _, _
  | .objectHasSelf _, hs, _, _ | .objectMinCardinality _ _, hs, _, _
  | .objectExactCardinality _ _, hs, _, _ | .objectMinCardinalityQ _ _ _, hs, _, _
  | .objectExactCardinalityQ _ _ _, hs, _, _ | .dataSomeValuesFrom _ _, hs, _, _
  | .dataMinCardinality _ _, hs, _, _ | .dataExactCardinality _ _, hs, _, _
  | .dataMinCardinalityQ _ _ _, hs, _, _ | .dataExactCardinalityQ _ _ _, hs, _, _ => by
    simp [ClassExpr.isSuper] at hs
theorem good_superAll (h : OHyp c) : ∀ {CEs : List ClassExpr}, ClassExpr.isSuperAll CEs = true →
    ClassExpr.wfAll CEs = true → InOL (c := c) CEs → GoodAll c CEs
  | [], _, _, _ => trivial
  | _ :: _, hs, hw, hi => by
    simp only [ClassExpr.isSuperAll, ClassExpr.wfAll, Bool.and_eq_true] at hs hw
    exact ⟨good_super h hs.1 hw.1 hi.head, good_superAll h hs.2 hw.2 hi.tail⟩
end

theorem good_equiv (h : OHyp c) {CE : ClassExpr} (hs : CE.isEquiv = true) (hw : CE.wf = true)
    (hi : InO (c := c) CE) : Good c CE :=
  good_sub h (equiv_subsup hs).1 hw hi

end Sound
end Full
end OwlRlPr1
