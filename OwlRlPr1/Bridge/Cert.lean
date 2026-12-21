import OwlRlPr1.Bridge.Arms

/-!
# OOCert's checkers, read through the pinned rules

`step_sound` combines the arm lemmas of `Bridge/Arms.lean`: a step that
`OOCert.checkStep` accepts, and that `armOK` does not refuse, has a
conclusion that holds in every structure satisfying Tables 4 to 9 in which
its premises hold. `cert_sound` lifts it to `OOCert.checkCert`, the
hash-set checker the `oo-cert` CLI runs, and `refutation_sound` to
`OOCert.checkRefutationFast`, the checker `oo-refute` runs, with one lemma
per contradiction arm.
-/

set_option linter.constructorNameAsVariable false
namespace OwlRlPr1
namespace Bridge
open Full Complete Rules
variable {M : Structure} {ι : OOCert.Term → M.D}

/-- Tables 4 to 9 without prp-key: what the arms use. It holds in every
model of `RLTheory D` (`TablesK.of_tables`) and of `RLTheoryGuarded D`
(`TablesK.of_guarded`, Bridge/Guarded.lean), because no OOCert arm is
prp-key. -/
structure TablesK (D : DatatypeMap) (M : Structure) : Prop where
  t4 : Pinned.Rules.T4 M
  t5 : T5K M
  t6 : Pinned.Rules.T6 M
  t7 : Pinned.Rules.T7 M
  t8 : Pinned.Rules.T8 D M
  t9 : Pinned.Rules.T9 M

theorem TablesK.of_tables {D : DatatypeMap} {M : Structure} (h : Pinned.Rules.Tables D M) :
    TablesK D M :=
  ⟨h.1, T5K.of_T5 h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The bridge refuses a cls-int1 step whose list is `rdf:nil` (Finding 10):
no pinned rule has a `LIST` of length 0. Every other step passes. -/
def armOK (st : OOCert.Step) : Bool :=
  match st.rule, st.premises with
  | .clsInt1, ⟨_, _, l⟩ :: _ => l != OOCert.V.nil
  | _, _ => true

theorem chain_sound (hv : Voc M ι) {inG : OOCert.Triple → Bool}
    (hg : ∀ t, inG t = true → HoldsT M ι t) :
    ∀ (ps : List OOCert.Triple) (l : OOCert.Term) (ms : List OOCert.Term) (q : List OOCert.Triple),
      OOCert.takeChain inG l ps = some (ms, q) →
      (l = OOCert.V.nil ∧ ms = []) ∨ ListSem M (ι l) (ms.map ι)
  | [], l, ms, q, h => by
      unfold OOCert.takeChain at h
      split at h
      · simp at h; exact Or.inl ⟨by assumption, h.1⟩
      · simp at h
  | [_], l, ms, q, h => by
      unfold OOCert.takeChain at h
      split at h
      · simp at h; exact Or.inl ⟨by assumption, h.1⟩
      · simp at h
  | ⟨l1, f, m⟩ :: ⟨l2, r, l'⟩ :: ps', l, ms, q, h => by
      unfold OOCert.takeChain at h
      split at h
      · simp at h; exact Or.inl ⟨by assumption, h.1⟩
      · rename_i hl
        simp only at h
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, hg1, hg2⟩ := hc
          have h1 := hg _ hg1
          have h2 := hg _ hg2
          simp only [HoldsT, hv.first, hv.rest] at h1 h2
          cases hr : OOCert.takeChain inG l' ps' with
          | none => rw [hr] at h; simp at h
          | some p =>
            obtain ⟨ms', q'⟩ := p
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            right
            rcases chain_sound hv hg ps' l' ms' q' hr with ⟨rfl, rfl⟩ | hL
            · rw [hv.nil] at h2
              exact ⟨h1, h2⟩
            · match ms', hL with
              | m' :: ms'', hL => exact ⟨h1, ι l', h2, hL⟩
        · simp at h

theorem allTyped_sound {k : OOCert.Triple → Bool} (hk : ∀ t, k t = true → HoldsT M ι t)
    (x : OOCert.Term) :
    ∀ (ms : List OOCert.Term) (ps : List OOCert.Triple), OOCert.allTyped x k ms ps = true →
      ∀ m ∈ ms, HoldsT M ι ⟨x, OOCert.V.type, m⟩
  | [], [], _ => by simp
  | m :: ms, ⟨x', t, m'⟩ :: ps, h => by
      simp only [OOCert.allTyped, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h
      intro m'' hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hk _ h1
      · exact allTyped_sound hk x' ms ps h2 m'' hm
  | [], _ :: _, h => by simp [OOCert.allTyped] at h
  | _ :: _, [], h => by simp [OOCert.allTyped] at h


theorem step_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {inG derived : OOCert.Triple → Bool}
    (hg : ∀ t, inG t = true → HoldsT M ι t) (hd : ∀ t, derived t = true → HoldsT M ι t)
    {st : OOCert.Step} (hs : OOCert.checkStep inG derived st = true) (ha : armOK st = true) :
    HoldsT M ι st.conclusion := by
  obtain ⟨h4, h5, h6, h7, _, h9⟩ := hT
  have hk : ∀ t, (inG t || derived t) = true → HoldsT M ι t := fun t h =>
    (Bool.or_eq_true_iff.1 h).elim (hg t) (hd t)
  obtain ⟨rule, ps, concl⟩ := st
  unfold OOCert.checkStep at hs
  split at hs <;> simp only [decide_eq_true_eq, Bool.and_eq_true] at hs

  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs2 hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs3 hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs5 hv h9 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs7 hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs9 hv h7 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_rdfs11 hv h9 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, rfl⟩ := hs
    exact arm_prpTrp hv h5 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_prpSymp hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_prpInv1 hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_prpInv2 hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, h1, rfl⟩ := hs; exact arm_eqSym hv h4 (hk _ h1)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_eqTrans hv h4 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_eqRepS hv h4 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_eqRepP hv h4 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_eqRepO hv h4 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, h1, rfl | rfl⟩ := hs
    · exact (arm_scmEqc1 hv h9 (hk _ h1)).1
    · exact (arm_scmEqc1 hv h9 (hk _ h1)).2
  · obtain ⟨rfl, h1, rfl | rfl⟩ := hs
    · exact (arm_scmEqp1 hv h9 (hk _ h1)).1
    · exact (arm_scmEqp1 hv h9 (hk _ h1)).2
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', rfl⟩ := hs
    exact arm_clsSvf1 hv h6 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', rfl⟩ := hs
    exact arm_clsAvf hv h6 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, rfl⟩ := hs
    exact arm_clsHv1 hv h6 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, rfl⟩ := hs
    exact arm_clsHv2 hv h6 (hk _ h1) (hk _ h2) (hk _ h3)
  · -- cls-int1
    rename_i hr hp
    simp only at hr hp; subst hr hp
    obtain ⟨⟨rfl, hc⟩, hm⟩ := hs
    split at hm
    · rename_i ms q hch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨hat, hp, ho⟩ := hm
      have hnil := ha
      simp only [armOK, bne_iff_ne, ne_eq] at hnil
      rcases chain_sound hv hg _ _ ms q hch with ⟨h0, _⟩ | hL
      · exact absurd h0 hnil
      · show HoldsT M ι concl
        have := arm_clsInt1 hv h6 (hg _ hc) hL (allTyped_sound hk _ _ _ hat)
        rw [← hp, ← ho] at this
        exact this
    · simp at hm
  · -- cls-int2
    obtain ⟨⟨rfl, hc⟩, hm⟩ := hs
    split at hm
    · rename_i ms x t c' hch
      simp only [decide_eq_true_eq] at hm
      obtain ⟨rfl, rfl, h1, hs', hp, ho⟩ := hm
      rcases chain_sound hv hg _ _ ms _ hch with ⟨_, rfl⟩ | hL
      · simp at ho
      · show HoldsT M ι concl
        have := arm_clsInt2 hv h6 (hg _ hc) hL (hk _ h1) ho
        rw [← hs', ← hp] at this
        exact this
    · simp at hm
  · -- cls-uni
    obtain ⟨⟨rfl, hc⟩, hm⟩ := hs
    split at hm
    · rename_i ms x t m hch
      simp only [decide_eq_true_eq] at hm
      obtain ⟨rfl, hmm, h1, rfl⟩ := hm
      rcases chain_sound hv hg _ _ ms _ hch with ⟨_, rfl⟩ | hL
      · simp at hmm
      · exact arm_clsUni hv h6 (hg _ hc) hL hmm (hk _ h1)
    · simp at hm
  · -- cls-oo
    obtain ⟨⟨rfl, hc⟩, hm⟩ := hs
    split at hm
    · rename_i ms hch
      simp only [decide_eq_true_eq] at hm
      obtain ⟨hmm, hp, ho⟩ := hm
      rcases chain_sound hv hg _ _ ms _ hch with ⟨_, rfl⟩ | hL
      · simp at hmm
      · show HoldsT M ι concl
        have := arm_clsOo hv h6 (hg _ hc) hL hmm
        rw [← hp, ← ho] at this
        exact this
    · simp at hm
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', h5', rfl⟩ := hs
    exact arm_scmSvf1 hv h9 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', h5', rfl⟩ := hs
    exact arm_scmSvf2 hv h9 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', h5', rfl⟩ := hs
    exact arm_scmAvf1 hv h9 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', h5', rfl⟩ := hs
    exact arm_scmAvf2 hv h9 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5')
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_scmDom1 hv h9 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_scmDom2 hv h9 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_scmRng1 hv h9 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, h1, h2, rfl⟩ := hs; exact arm_scmRng2 hv h9 (hk _ h1) (hk _ h2)
  · simp at hs


/-- `OOCert.checkAll` with the refusal guard: every conclusion holds. -/
theorem checkAll_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {inG : OOCert.Triple → Bool} (hg : ∀ t, inG t = true → HoldsT M ι t) :
    ∀ (steps : List OOCert.Step) (S : Std.HashSet OOCert.Triple),
      (∀ t, S.contains t = true → HoldsT M ι t) → OOCert.checkAll inG steps S = true →
      steps.all armOK = true → ∀ st ∈ steps, HoldsT M ι st.conclusion
  | [], _, _, _, _ => by simp
  | st :: rest, S, hS, h, ha => by
      simp only [OOCert.checkAll, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have h1 := step_sound hT hv hg hS h.1 ha.1
      have hS' : ∀ t, (S.insert st.conclusion).contains t = true → HoldsT M ι t := by
        intro t ht
        rw [Std.HashSet.contains_insert] at ht
        rcases Bool.or_eq_true_iff.1 ht with ht | ht
        · rw [beq_iff_eq] at ht; rw [← ht]; exact h1
        · exact hS t ht
      intro st' hst'
      rcases List.mem_cons.1 hst' with rfl | hst'
      · exact h1
      · exact checkAll_sound hT hv hg rest _ hS' h.2 ha.2 st' hst'

/-- **OOCert's certificate checker, read through the pinned rules.** If
`OOCert.checkCert G steps` accepts and no step is refused, every conclusion
holds in every structure that satisfies Tables 4 to 9 and the asserted
triples. -/
theorem cert_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {G : List OOCert.Triple} {steps : List OOCert.Step} (hG : ∀ t ∈ G, HoldsT M ι t)
    (h : OOCert.checkCert G steps = true) (ha : steps.all armOK = true) :
    ∀ st ∈ steps, HoldsT M ι st.conclusion :=
  checkAll_sound hT hv (fun t ht => hG t (by
      rw [Std.HashSet.contains_ofList] at ht; exact List.contains_iff_mem.1 ht))
    steps ∅ (fun t ht => by simp at ht) h ha

/-- `OOCert.checkAllL`, the list version used by `checkRefutationWith`. -/
theorem checkAllL_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {inG : OOCert.Triple → Bool} (hg : ∀ t, inG t = true → HoldsT M ι t) :
    ∀ (steps : List OOCert.Step) (S : List OOCert.Triple),
      (∀ t ∈ S, HoldsT M ι t) → OOCert.checkAllL inG steps S = true →
      steps.all armOK = true → ∀ st ∈ steps, HoldsT M ι st.conclusion
  | [], _, _, _, _ => by simp
  | st :: rest, S, hS, h, ha => by
      simp only [OOCert.checkAllL, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have h1 := step_sound hT hv hg (fun t ht => hS t (of_decide_eq_true ht)) h.1 ha.1
      intro st' hst'
      rcases List.mem_cons.1 hst' with rfl | hst'
      · exact h1
      · exact checkAllL_sound hT hv hg rest _ (fun t ht => by
          rcases List.mem_cons.1 ht with rfl | ht
          · exact h1
          · exact hS t ht) h.2 ha.2 st' hst'

/-! ## One lemma per contradiction arm of `checkRefuteStep` -/

section RArms
variable (hv : Voc M ι)
include hv

/-- cax-dw (t7_r5). -/
theorem rarm_caxDw (h : Pinned.Rules.T7 M) {c1 c2 x : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.RV.disjointWith, c2⟩) (h2 : HoldsT M ι ⟨x, OOCert.V.type, c1⟩)
    (h3 : HoldsT M ι ⟨x, OOCert.V.type, c2⟩) : False := by
  simp only [HoldsT, hv.type, hv.disjointWith] at *; exact caxDw_ap h h1 h2 h3

/-- cls-com (t6_r8). -/
theorem rarm_clsCom (h : Pinned.Rules.T6 M) {c1 c2 x : OOCert.Term}
    (h1 : HoldsT M ι ⟨c1, OOCert.RV.complementOf, c2⟩) (h2 : HoldsT M ι ⟨x, OOCert.V.type, c1⟩)
    (h3 : HoldsT M ι ⟨x, OOCert.V.type, c2⟩) : False := by
  simp only [HoldsT, hv.type, hv.complementOf] at *; exact clsCom_ap h h1 h2 h3

/-- cls-nothing2 (t6_r4). -/
theorem rarm_clsNothing2 (h : Pinned.Rules.T6 M) {x : OOCert.Term}
    (h1 : HoldsT M ι ⟨x, OOCert.V.type, OOCert.RV.nothing⟩) : False := by
  simp only [HoldsT, hv.type, hv.nothing] at *; exact clsNothing2_ap h h1

/-- prp-irp (t5_r7). -/
theorem rarm_prpIrp (h : T5K M) {p x : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.type, OOCert.RV.irreflexiveProperty⟩)
    (h2 : HoldsT M ι ⟨x, p, x⟩) : False := by
  simp only [HoldsT, hv.type, hv.irreflexiveProperty] at *; exact prpIrp_ap h h1 h2

/-- prp-asyp (t5_r9). -/
theorem rarm_prpAsyp (h : T5K M) {p x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨p, OOCert.V.type, OOCert.RV.asymmetricProperty⟩)
    (h2 : HoldsT M ι ⟨x, p, y⟩) (h3 : HoldsT M ι ⟨y, p, x⟩) : False := by
  simp only [HoldsT, hv.type, hv.asymmetricProperty] at *; exact prpAsyp_ap h h1 h2 h3

/-- prp-pdw (t5_r15). -/
theorem rarm_prpPdw (h : T5K M) {p1 p2 x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨p1, OOCert.RV.propertyDisjointWith, p2⟩)
    (h2 : HoldsT M ι ⟨x, p1, y⟩) (h3 : HoldsT M ι ⟨x, p2, y⟩) : False := by
  simp only [HoldsT, hv.propertyDisjointWith] at *; exact prpPdw_ap h h1 h2 h3

/-- eq-diff1 (t4_r8). -/
theorem rarm_eqDiff1 (h : Pinned.Rules.T4 M) {x y : OOCert.Term}
    (h1 : HoldsT M ι ⟨x, OOCert.V.sameAs, y⟩) (h2 : HoldsT M ι ⟨x, OOCert.RV.differentFrom, y⟩) :
    False := by
  simp only [HoldsT, hv.sameAs, hv.differentFrom] at *; exact eqDiff1_ap h h1 h2

/-- prp-npa1 (t5_r20). -/
theorem rarm_prpNpa1 (h : T5K M) {n i p j : OOCert.Term}
    (h1 : HoldsT M ι ⟨n, OOCert.RV.sourceIndividual, i⟩)
    (h2 : HoldsT M ι ⟨n, OOCert.RV.assertionProperty, p⟩)
    (h3 : HoldsT M ι ⟨n, OOCert.RV.targetIndividual, j⟩) (h4 : HoldsT M ι ⟨i, p, j⟩) : False := by
  simp only [HoldsT, hv.sourceIndividual, hv.assertionProperty, hv.targetIndividual] at *
  exact prpNpa1_ap h h1 h2 h3 h4

/-- prp-npa2 (t5_r21). -/
theorem rarm_prpNpa2 (h : T5K M) {n i p j : OOCert.Term}
    (h1 : HoldsT M ι ⟨n, OOCert.RV.sourceIndividual, i⟩)
    (h2 : HoldsT M ι ⟨n, OOCert.RV.assertionProperty, p⟩)
    (h3 : HoldsT M ι ⟨n, OOCert.RV.targetValue, j⟩) (h4 : HoldsT M ι ⟨i, p, j⟩) : False := by
  simp only [HoldsT, hv.sourceIndividual, hv.assertionProperty, hv.targetValue] at *
  exact prpNpa2_ap h h1 h2 h3 h4

/-- cls-maxc1 (t6_r14). -/
theorem rarm_clsMaxc1 (h : Pinned.Rules.T6 M) {c p u v : OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.RV.maxCardinality, OOCert.RV.zero⟩)
    (h2 : HoldsT M ι ⟨c, OOCert.V.onProperty, p⟩) (h3 : HoldsT M ι ⟨u, OOCert.V.type, c⟩)
    (h4 : HoldsT M ι ⟨u, p, v⟩) : False := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.maxCardinality, hv.zero] at *
  exact clsMaxc1_ap h h1 h2 h3 h4

/-- cls-maxqc1 (t6_r16). -/
theorem rarm_clsMaxqc1 (h : Pinned.Rules.T6 M) {c p f u v : OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.RV.maxQualifiedCardinality, OOCert.RV.zero⟩)
    (h2 : HoldsT M ι ⟨c, OOCert.V.onProperty, p⟩) (h3 : HoldsT M ι ⟨c, OOCert.RV.onClass, f⟩)
    (h4 : HoldsT M ι ⟨u, OOCert.V.type, c⟩) (h5 : HoldsT M ι ⟨u, p, v⟩)
    (h6 : HoldsT M ι ⟨v, OOCert.V.type, f⟩) : False := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.maxQualifiedCardinality, hv.zero, hv.onClass] at *
  exact clsMaxqc1_ap h h1 h2 h3 h4 h5 h6

/-- cls-maxqc2 (t6_r17). -/
theorem rarm_clsMaxqc2 (h : Pinned.Rules.T6 M) {c p u v : OOCert.Term}
    (h1 : HoldsT M ι ⟨c, OOCert.RV.maxQualifiedCardinality, OOCert.RV.zero⟩)
    (h2 : HoldsT M ι ⟨c, OOCert.V.onProperty, p⟩)
    (h3 : HoldsT M ι ⟨c, OOCert.RV.onClass, OOCert.RV.thing⟩)
    (h4 : HoldsT M ι ⟨u, OOCert.V.type, c⟩) (h5 : HoldsT M ι ⟨u, p, v⟩) : False := by
  simp only [HoldsT, hv.type, hv.onProperty, hv.maxQualifiedCardinality, hv.zero, hv.onClass,
    hv.thing] at *
  exact clsMaxqc2_ap h h1 h2 h3 h4 h5

end RArms

theorem refute_step_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {k : OOCert.Triple → Bool} (hk : ∀ t, k t = true → HoldsT M ι t)
    {rs : OOCert.RefuteStep} (hs : OOCert.checkRefuteStep k rs = true) : False := by
  obtain ⟨h4, h5, h6, h7, _, _⟩ := hT
  obtain ⟨rule, ps⟩ := rs
  unfold OOCert.checkRefuteStep at hs
  split at hs <;> (try simp only [decide_eq_true_eq] at hs)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hs
    exact rarm_caxDw hv h7 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hs
    exact rarm_clsCom hv h6 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, h1⟩ := hs
    exact rarm_clsNothing2 hv h6 (hk _ h1)
  · obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hs
    exact rarm_prpIrp hv h5 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hs
    exact rarm_prpAsyp hv h5 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hs
    exact rarm_prpPdw hv h5 (hk _ h1) (hk _ h2) (hk _ h3)
  · obtain ⟨rfl, rfl, rfl, rfl, h1, h2⟩ := hs
    exact rarm_eqDiff1 hv h4 (hk _ h1) (hk _ h2)
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4'⟩ := hs
    exact rarm_prpNpa1 hv h5 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4'⟩ := hs
    exact rarm_prpNpa2 hv h5 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4'⟩ := hs
    exact rarm_clsMaxc1 hv h6 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      h1, h2, h3, h4', h5', h6'⟩ := hs
    exact rarm_clsMaxqc1 hv h6 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5') (hk _ h6')
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4', h5'⟩ := hs
    exact rarm_clsMaxqc2 hv h6 (hk _ h1) (hk _ h2) (hk _ h3) (hk _ h4') (hk _ h5')
  · simp at hs

/-- **OOCert's refutation checker, read through the pinned rules.** If
`OOCert.checkRefutationFast G r` accepts and no prefix step is refused, no
structure satisfies Tables 4 to 9 and the asserted triples. -/
theorem refutation_sound {D : DatatypeMap} (hT : TablesK D M) (hv : Voc M ι)
    {G : List OOCert.Triple} {r : OOCert.Refutation} (hG : ∀ t ∈ G, HoldsT M ι t)
    (h : OOCert.checkRefutationFast G r = true) (ha : r.steps.all armOK = true) : False := by
  simp only [OOCert.checkRefutationFast, OOCert.checkRefutationWith, Bool.and_eq_true] at h
  have hg : ∀ t, (Std.HashSet.ofList G).contains t = true → HoldsT M ι t := fun t ht => hG t (by
    rw [Std.HashSet.contains_ofList] at ht; exact List.contains_iff_mem.1 ht)
  have hp := checkAllL_sound hT hv hg r.steps [] (by simp) h.1 ha
  exact refute_step_sound hT hv (fun t ht => by
    rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · exact hg t ht
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 (of_decide_eq_true ht)
      exact hp st hst) h.2

end Bridge
end OwlRlPr1
