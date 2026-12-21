import OwlRlPr1.Full.SafeModel

/-!
# Every rule holds in the safe model

One theorem per rule of Tables 4-9 (for a schema, per instance), then
`rules_hold`: for a safe graph, `model D G` satisfies `RLTheory D`, and
`graph_holds`: it satisfies FO(G) under both readings.
-/

set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace OwlRlPr1
namespace Full
namespace SafeModel

variable {D : DatatypeMap} {G : Graph}

open Rules

attribute [local simp] holds_tr Rules.sameAs Rules.owl Rules.rdfType Rules.sco Rules.spo
  Rules.eqc Rules.eqp Rules.dom Rules.rng Rules.onProperty Rules.rdfFirst Rules.rdfRest Rules.rdfNil
  Head.holds

/-- A rule whose body has an atom that never holds. -/
theorem vacuous {r : Rule} {a : Atom} (ha : a ∈ r.body)
    (hf : ∀ σ : Var → SD D.Val, ¬ a.holds (model D G) σ) : r.Holds (model D G) :=
  fun σ hb => absurd (hb a ha) (hf σ)

theorem never {s o : Term} {i : IRI} (h : i ∈ falsePreds) :
    ∀ σ : Var → SD D.Val, ¬ (Rules.tr s (Rules.c i) o).holds (model D G) σ :=
  fun σ => by simpa using T_none (G := G) h (s.eval (model D G) σ) (o.eval (model D G) σ)

theorem neverType {s : Term} {i : IRI} (h : i ∈ falseTypes) :
    ∀ σ : Var → SD D.Val, ¬ (Rules.tr s Rules.rdfType (Rules.c i)).holds (model D G) σ :=
  fun σ => by simpa using typeOK_none (G := G) h (s.eval (model D G) σ)

macro "vac_pred" r:ident a:term:max : tactic =>
  `(tactic| exact vacuous (a := $a) (by simp [$r:ident]) (never (by decide)))
macro "vac_type" r:ident a:term:max : tactic =>
  `(tactic| exact vacuous (a := $a) (by simp [$r:ident]) (neverType (by decide)))

/-! ## Table 4 -/

theorem eqRef_holds : eqRef.Holds (model D G) := by
  intro σ _ a ha
  simp only [eqRef, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp

theorem eqSym_holds : eqSym.Holds (model D G) := by
  intro σ hb a ha
  simp only [eqSym, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqSym])
  simp at h ⊢; exact h.symm

theorem eqTrans_holds : eqTrans.Holds (model D G) := by
  intro σ hb a ha
  simp only [eqTrans, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqTrans])
  have h2 := hb (tr (v "y") Rules.sameAs (v "z")) (by simp [eqTrans])
  simp at h1 h2 ⊢; exact h1.trans h2

theorem eqRepS_holds : eqRepS.Holds (model D G) := by
  intro σ hb a ha
  simp only [eqRepS, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "s") Rules.sameAs (v "s'")) (by simp [eqRepS])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepS])
  simp at h1 h2 ⊢; rw [← h1]; exact h2

theorem eqRepP_holds : eqRepP.Holds (model D G) := by
  intro σ hb a ha
  simp only [eqRepP, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "p") Rules.sameAs (v "p'")) (by simp [eqRepP])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepP])
  simp at h1 h2 ⊢; rw [← h1]; exact h2

theorem eqRepO_holds : eqRepO.Holds (model D G) := by
  intro σ hb a ha
  simp only [eqRepO, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (v "o") Rules.sameAs (v "o'")) (by simp [eqRepO])
  have h2 := hb (tr (v "s") (v "p") (v "o")) (by simp [eqRepO])
  simp at h1 h2 ⊢; rw [← h1]; exact h2

theorem eqDiff1_holds : eqDiff1.Holds (model D G) := by
  intro σ hb
  have h1 := hb (tr (v "x") Rules.sameAs (v "y")) (by simp [eqDiff1])
  have h2 := hb (tr (v "x") (Rules.owl "differentFrom") (v "y")) (by simp [eqDiff1])
  simp at h1 h2; exact h2 h1

theorem eqDiff2_holds (n i j : Nat) : (eqDiff2 n i j).Holds (model D G) := by vac_type eqDiff2 (tr (v "x") Rules.rdfType (Rules.owl "AllDifferent"))
theorem eqDiff3_holds (n i j : Nat) : (eqDiff3 n i j).Holds (model D G) := by vac_type eqDiff3 (tr (v "x") Rules.rdfType (Rules.owl "AllDifferent"))

/-! ## Table 5 -/

theorem prpAp_holds (ap : IRI) : (prpAp ap).Holds (model D G) := by
  intro σ _ a ha
  simp only [prpAp, List.mem_singleton] at ha; subst ha
  simp; exact typeOK_all (by decide) _

theorem prpDom_holds : prpDom.Holds (model D G) := by vac_pred prpDom (tr (v "p") Rules.dom (v "c"))
theorem prpRng_holds : prpRng.Holds (model D G) := by vac_pred prpRng (tr (v "p") Rules.rng (v "c"))
theorem prpFp_holds : prpFp.Holds (model D G) := by vac_type prpFp (tr (v "p") Rules.rdfType (Rules.owl "FunctionalProperty"))
theorem prpIfp_holds : prpIfp.Holds (model D G) := by vac_type prpIfp (tr (v "p") Rules.rdfType (Rules.owl "InverseFunctionalProperty"))
theorem prpIrp_holds : prpIrp.Holds (model D G) := by vac_type prpIrp (tr (v "p") Rules.rdfType (Rules.owl "IrreflexiveProperty"))
theorem prpSymp_holds : prpSymp.Holds (model D G) := by vac_type prpSymp (tr (v "p") Rules.rdfType (Rules.owl "SymmetricProperty"))
theorem prpAsyp_holds : prpAsyp.Holds (model D G) := by vac_type prpAsyp (tr (v "p") Rules.rdfType (Rules.owl "AsymmetricProperty"))
theorem prpTrp_holds : prpTrp.Holds (model D G) := by vac_type prpTrp (tr (v "p") Rules.rdfType (Rules.owl "TransitiveProperty"))

theorem prpSpo1_holds : prpSpo1.Holds (model D G) := by
  intro σ hb a ha
  simp only [prpSpo1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [prpSpo1])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpSpo1])
  simp at h1 h2 ⊢; rw [← h1]; exact h2

theorem prpSpo2_holds (n : Nat) : (prpSpo2 n).Holds (model D G) := by vac_pred prpSpo2 (tr (v "p") (Rules.owl "propertyChainAxiom") (v "x"))

theorem prpEqp1_holds : prpEqp1.Holds (model D G) := by
  intro σ hb a ha
  simp only [prpEqp1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [prpEqp1])
  have h2 := hb (tr (v "x") (vi "p" 1) (v "y")) (by simp [prpEqp1])
  simp at h1 h2 ⊢; rw [← h1]; exact h2

theorem prpEqp2_holds : prpEqp2.Holds (model D G) := by
  intro σ hb a ha
  simp only [prpEqp2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [prpEqp2])
  have h2 := hb (tr (v "x") (vi "p" 2) (v "y")) (by simp [prpEqp2])
  simp at h1 h2 ⊢; rw [h1]; exact h2

theorem prpPdw_holds : prpPdw.Holds (model D G) := by vac_pred prpPdw (tr (vi "p" 1) (Rules.owl "propertyDisjointWith") (vi "p" 2))
theorem prpAdp_holds (n i j : Nat) : (prpAdp n i j).Holds (model D G) := by vac_type prpAdp (tr (v "x") Rules.rdfType (Rules.owl "AllDisjointProperties"))
theorem prpInv1_holds : prpInv1.Holds (model D G) := by vac_pred prpInv1 (tr (vi "p" 1) (Rules.owl "inverseOf") (vi "p" 2))
theorem prpInv2_holds : prpInv2.Holds (model D G) := by vac_pred prpInv2 (tr (vi "p" 1) (Rules.owl "inverseOf") (vi "p" 2))
theorem prpKey_holds (n : Nat) : (prpKey n).Holds (model D G) := by vac_pred prpKey (tr (v "c") (Rules.owl "hasKey") (v "u"))
theorem prpNpa1_holds : prpNpa1.Holds (model D G) := by vac_pred prpNpa1 (tr (v "x") (Rules.owl "sourceIndividual") (vi "i" 1))
theorem prpNpa2_holds : prpNpa2.Holds (model D G) := by vac_pred prpNpa2 (tr (v "x") (Rules.owl "sourceIndividual") (v "i"))

/-! ## Table 6 -/

theorem clsThing_holds : clsThing.Holds (model D G) := by
  intro σ _ a ha
  simp only [clsThing, List.mem_singleton] at ha; subst ha
  simp; exact typeOK_all (by decide) _

theorem clsNothing1_holds : clsNothing1.Holds (model D G) := by
  intro σ _ a ha
  simp only [clsNothing1, List.mem_singleton] at ha; subst ha
  simp; exact typeOK_all (by decide) _

theorem clsNothing2_holds : clsNothing2.Holds (model D G) := by vac_type clsNothing2 (tr (v "x") Rules.rdfType (Rules.c V.owlNothing))

theorem clsInt1_holds (hS : Safe G = true) (n : Nat) : (clsInt1 n).Holds (model D G) := by
  intro σ hb a ha
  simp only [clsInt1, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "c") (Rules.owl "intersectionOf") (v "x")) (by simp [clsInt1])
  simp at h ⊢
  exact subject_free hS (Or.inl rfl) h _

theorem clsInt2_holds (hS : Safe G = true) (n : Nat) : (clsInt2 n).Holds (model D G) := by
  intro σ hb a ha
  simp only [clsInt2, List.mem_map] at ha
  obtain ⟨ck, hck, rfl⟩ := ha
  simp
  exact list_elem_free hS hb (tag := "L") (h := v "x") (es := idx "c" n)
    (fun a ha => by simp only [clsInt2, List.mem_append]; exact Or.inl (Or.inr ha)) hck _

theorem clsUni_holds (hS : Safe G = true) (n i : Nat) : (clsUni n i).Holds (model D G) := by
  intro σ hb a ha
  simp only [clsUni, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "c") (Rules.owl "unionOf") (v "x")) (by simp [clsUni])
  simp at h ⊢
  exact subject_free hS (Or.inr (Or.inl rfl)) h _

theorem clsCom_holds : clsCom.Holds (model D G) := by vac_pred clsCom (tr (vi "c" 1) (Rules.owl "complementOf") (vi "c" 2))

theorem clsSvf1_holds (hS : Safe G = true) : clsSvf1.Holds (model D G) := by
  intro σ hb a ha
  simp only [clsSvf1, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") (Rules.owl "someValuesFrom") (v "y")) (by simp [clsSvf1])
  simp at h ⊢
  exact subject_free hS (Or.inr (Or.inr (Or.inl rfl))) h _

theorem clsSvf2_holds (hS : Safe G = true) : clsSvf2.Holds (model D G) := by
  intro σ hb a ha
  simp only [clsSvf2, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") (Rules.owl "someValuesFrom") (Rules.c V.owlThing)) (by simp [clsSvf2])
  simp at h ⊢
  exact subject_free hS (Or.inr (Or.inr (Or.inl rfl))) h _

theorem clsAvf_holds (hS : Safe G = true) : clsAvf.Holds (model D G) := by
  intro σ hb a ha
  simp only [clsAvf, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") (Rules.owl "allValuesFrom") (v "y")) (by simp [clsAvf])
  simp at h ⊢
  exact avf_object_free hS h _

theorem clsHv1_holds (hS : Safe G = true) : clsHv1.Holds (model D G) := by
  intro σ hb a ha
  simp only [clsHv1, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") Rules.onProperty (v "p")) (by simp [clsHv1])
  simp at h ⊢
  exact onProperty_free hS h _ _

theorem clsHv2_holds (hS : Safe G = true) : clsHv2.Holds (model D G) := by
  intro σ hb a ha
  simp only [clsHv2, List.mem_singleton] at ha; subst ha
  have h := hb (tr (v "x") (Rules.owl "hasValue") (v "y")) (by simp [clsHv2])
  simp at h ⊢
  exact subject_free hS (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h _

theorem clsMaxc1_holds : clsMaxc1.Holds (model D G) := by vac_pred clsMaxc1 (tr (v "x") (Rules.owl "maxCardinality") (Rules.nn 0))
theorem clsMaxc2_holds : clsMaxc2.Holds (model D G) := by vac_pred clsMaxc2 (tr (v "x") (Rules.owl "maxCardinality") (Rules.nn 1))
theorem clsMaxqc1_holds : clsMaxqc1.Holds (model D G) := by vac_pred clsMaxqc1 (tr (v "x") (Rules.owl "onClass") (v "c"))
theorem clsMaxqc2_holds : clsMaxqc2.Holds (model D G) := by vac_pred clsMaxqc2 (tr (v "x") (Rules.owl "onClass") (Rules.c V.owlThing))
theorem clsMaxqc3_holds : clsMaxqc3.Holds (model D G) := by vac_pred clsMaxqc3 (tr (v "x") (Rules.owl "onClass") (v "c"))
theorem clsMaxqc4_holds : clsMaxqc4.Holds (model D G) := by vac_pred clsMaxqc4 (tr (v "x") (Rules.owl "onClass") (Rules.c V.owlThing))

theorem clsOo_holds (hS : Safe G = true) (n : Nat) : (clsOo n).Holds (model D G) := by
  intro σ hb a ha
  simp only [clsOo, List.mem_map] at ha
  obtain ⟨yk, -, rfl⟩ := ha
  have h := hb (tr (v "c") (Rules.owl "oneOf") (v "x")) (by simp [clsOo])
  simp at h ⊢
  exact subject_free hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h _

/-! ## Table 7 -/

theorem caxSco_holds : caxSco.Holds (model D G) := by
  intro σ hb a ha
  simp only [caxSco, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [caxSco])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [caxSco])
  simp at h1 h2 ⊢; exact h1 _ h2

theorem caxEqc1_holds : caxEqc1.Holds (model D G) := by
  intro σ hb a ha
  simp only [caxEqc1, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [caxEqc1])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 1)) (by simp [caxEqc1])
  simp at h1 h2 ⊢; exact (h1 _).1 h2

theorem caxEqc2_holds : caxEqc2.Holds (model D G) := by
  intro σ hb a ha
  simp only [caxEqc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [caxEqc2])
  have h2 := hb (tr (v "x") Rules.rdfType (vi "c" 2)) (by simp [caxEqc2])
  simp at h1 h2 ⊢; exact (h1 _).2 h2

theorem caxDw_holds : caxDw.Holds (model D G) := by vac_pred caxDw (tr (vi "c" 1) (Rules.owl "disjointWith") (vi "c" 2))
theorem caxAdc_holds (n i j : Nat) : (caxAdc n i j).Holds (model D G) := by vac_type caxAdc (tr (v "x") Rules.rdfType (Rules.owl "AllDisjointClasses"))

/-! ## Table 8 -/

theorem dtType1_holds (dt : IRI) : (dtType1 dt).Holds (model D G) := by
  intro σ _ a ha
  simp only [dtType1, List.mem_singleton] at ha; subst ha
  simp; exact typeOK_all (by decide) _

theorem tk_dt {dt : IRI} (hdt : dt ∈ rlDatatypes) (hl : dt ≠ V.rdfsLiteral) :
    typeKind dt = .dt := by
  have : ∀ d ∈ rlDatatypes, d ≠ V.rdfsLiteral → typeKind d = .dt := by decide
  exact this dt hdt hl

theorem dtType2_holds {lt : Literal} {dt : IRI} {v : D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hin : D.InValueSpace dt v) : (dtType2 lt dt).Holds (model D G) := by
  intro σ _ a ha
  simp only [dtType2, List.mem_singleton] at ha; subst ha
  simp only [Head.holds, List.mem_singleton, forall_eq, holds_tr, eval_lit, eval_c, Rules.rdfType,
    T_type]
  have hc : cst D (.lit lt) = .val v := by simp [cst, hv]
  rw [hc]
  rcases hin with rfl | ⟨hn, hvs⟩
  · exact typeOK_all (i := V.rdfsLiteral) (by decide) _
  · by_cases hl : dt = V.rdfsLiteral
    · subst hl; exact typeOK_all (i := V.rdfsLiteral) (by decide) _
    · simp only [typeOK, tk_dt hdt hl]
      exact ⟨v, rfl, hn, hvs⟩

theorem dtEq_holds {lt₁ lt₂ : Literal} {v : D.Val} (h₁ : D.value lt₁ = some v)
    (h₂ : D.value lt₂ = some v) : (dtEq lt₁ lt₂).Holds (model D G) := by
  intro σ _ a ha
  simp only [dtEq, List.mem_singleton] at ha; subst ha
  simp [cst, h₁, h₂]

theorem dtDiff_holds {lt₁ lt₂ : Literal} {v₁ v₂ : D.Val} (h₁ : D.value lt₁ = some v₁)
    (h₂ : D.value lt₂ = some v₂) (hne : v₁ ≠ v₂) : (dtDiff lt₁ lt₂).Holds (model D G) := by
  intro σ _ a ha
  simp only [dtDiff, List.mem_singleton] at ha; subst ha
  simp [cst, h₁, h₂, hne]

theorem dtNotType_holds {lt : Literal} {dt : IRI} {v : D.Val} (hdt : dt ∈ rlDatatypes)
    (hv : D.value lt = some v) (hnot : D.NotInValueSpace dt v) :
    (dtNotType lt dt).Holds (model D G) := by
  intro σ hb
  have h := hb (tr (Rules.lit lt) Rules.rdfType (Rules.c dt)) (by simp [dtNotType])
  simp only [holds_tr, eval_lit, eval_c, Rules.rdfType, T_type] at h
  have hc : cst D (.lit lt) = .val v := by simp [cst, hv]
  rw [hc] at h
  obtain ⟨hn, hvs⟩ := hnot
  have hl : dt ≠ V.rdfsLiteral := by
    intro he; subst he; rw [D.ndt_literal] at hn; exact absurd hn (by decide)
  simp only [typeOK, tk_dt hdt hl] at h
  obtain ⟨w, hw, -, hw'⟩ := h
  cases hw; exact hvs hw'

/-! ## Table 9 -/

theorem scmCls_holds : scmCls.Holds (model D G) := by
  intro σ _ a ha
  simp only [scmCls, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp
  · exact fun _ _ => typeOK_all (by decide) _
  · exact fun x h => absurd h (typeOK_none (by decide) x)

theorem scmSco_holds : scmSco.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmSco, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmSco])
  have h2 := hb (tr (vi "c" 2) Rules.sco (vi "c" 3)) (by simp [scmSco])
  simp at h1 h2 ⊢; exact fun x h => h2 x (h1 x h)

theorem scmEqc1_holds : scmEqc1.Holds (model D G) := by
  intro σ hb a ha
  have h1 := hb (tr (vi "c" 1) Rules.eqc (vi "c" 2)) (by simp [scmEqc1])
  simp only [scmEqc1, List.mem_cons, List.mem_nil_iff, or_false] at ha
  simp at h1
  rcases ha with rfl | rfl <;> simp
  · exact fun x => (h1 x).1
  · exact fun x => (h1 x).2

theorem scmEqc2_holds : scmEqc2.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmEqc2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "c" 1) Rules.sco (vi "c" 2)) (by simp [scmEqc2])
  have h2 := hb (tr (vi "c" 2) Rules.sco (vi "c" 1)) (by simp [scmEqc2])
  simp at h1 h2 ⊢; exact fun x => ⟨h1 x, h2 x⟩

theorem scmOp_holds : scmOp.Holds (model D G) := by
  intro σ _ a ha
  simp only [scmOp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;> simp

theorem scmDp_holds : scmDp.Holds (model D G) := by
  intro σ _ a ha
  simp only [scmDp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;> simp

theorem scmSpo_holds : scmSpo.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmSpo, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmSpo])
  have h2 := hb (tr (vi "p" 2) Rules.spo (vi "p" 3)) (by simp [scmSpo])
  simp at h1 h2 ⊢; exact h1.trans h2

theorem scmEqp1_holds : scmEqp1.Holds (model D G) := by
  intro σ hb a ha
  have h1 := hb (tr (vi "p" 1) Rules.eqp (vi "p" 2)) (by simp [scmEqp1])
  simp only [scmEqp1, List.mem_cons, List.mem_nil_iff, or_false] at ha
  simp at h1
  rcases ha with rfl | rfl <;> simp [h1]

theorem scmEqp2_holds : scmEqp2.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmEqp2, List.mem_singleton] at ha; subst ha
  have h1 := hb (tr (vi "p" 1) Rules.spo (vi "p" 2)) (by simp [scmEqp2])
  simp at h1 ⊢; exact h1

theorem scmDom1_holds : scmDom1.Holds (model D G) := by vac_pred scmDom1 (tr (v "p") Rules.dom (vi "c" 1))
theorem scmDom2_holds : scmDom2.Holds (model D G) := by vac_pred scmDom2 (tr (vi "p" 2) Rules.dom (v "c"))
theorem scmRng1_holds : scmRng1.Holds (model D G) := by vac_pred scmRng1 (tr (v "p") Rules.rng (vi "c" 1))
theorem scmRng2_holds : scmRng2.Holds (model D G) := by vac_pred scmRng2 (tr (vi "p" 2) Rules.rng (v "c"))

theorem scmHv_holds (hS : Safe G = true) : scmHv.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmHv, List.mem_singleton] at ha; subst ha
  have h := hb (tr (vi "c" 2) (Rules.owl "hasValue") (v "i")) (by simp [scmHv])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h x

theorem scmSvf1_holds (hS : Safe G = true) : scmSvf1.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmSvf1, List.mem_singleton] at ha; subst ha
  have h := hb (tr (vi "c" 2) (Rules.owl "someValuesFrom") (vi "y" 2)) (by simp [scmSvf1])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inr (Or.inl rfl))) h x

theorem scmSvf2_holds (hS : Safe G = true) : scmSvf2.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmSvf2, List.mem_singleton] at ha; subst ha
  have h := hb (tr (vi "c" 2) (Rules.owl "someValuesFrom") (v "y")) (by simp [scmSvf2])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inr (Or.inl rfl))) h x

theorem scmAvf1_holds (hS : Safe G = true) : scmAvf1.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmAvf1, List.mem_singleton] at ha; subst ha
  have h := hb (tr (vi "c" 2) (Rules.owl "allValuesFrom") (vi "y" 2)) (by simp [scmAvf1])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h x

theorem scmAvf2_holds (hS : Safe G = true) : scmAvf2.Holds (model D G) := by
  intro σ hb a ha
  simp only [scmAvf2, List.mem_singleton] at ha; subst ha
  have h := hb (tr (vi "c" 1) (Rules.owl "allValuesFrom") (v "y")) (by simp [scmAvf2])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h x

theorem scmInt_holds (hS : Safe G = true) (n : Nat) : (scmInt n).Holds (model D G) := by
  intro σ hb a ha
  simp only [scmInt, List.mem_map] at ha
  obtain ⟨ck, hck, rfl⟩ := ha
  simp
  exact fun x _ => list_elem_free hS hb (tag := "L") (h := v "x") (es := idx "c" n)
    (fun a ha => by simp only [scmInt, List.mem_append]; exact Or.inr ha) hck x

theorem scmUni_holds (hS : Safe G = true) (n : Nat) : (scmUni n).Holds (model D G) := by
  intro σ hb a ha
  simp only [scmUni, List.mem_map] at ha
  obtain ⟨ck, -, rfl⟩ := ha
  have h := hb (tr (v "c") (Rules.owl "unionOf") (v "x")) (by simp [scmUni])
  simp at h ⊢
  exact fun x _ => subject_free hS (Or.inr (Or.inl rfl)) h x

/-! ## All rules, and the graph -/

/-- For a safe graph, every instance of every rule holds in `model D G`. -/
theorem rules_hold (hS : Safe G = true) :
    ∀ (nm : RuleName) (r : Rule), nm.Inst D r → r.Holds (model D G) := by
  intro nm r hr
  cases nm
  all_goals first
    | (subst hr; first
        | exact eqRef_holds | exact eqSym_holds | exact eqTrans_holds | exact eqRepS_holds
        | exact eqRepP_holds | exact eqRepO_holds | exact eqDiff1_holds | exact prpDom_holds
        | exact prpRng_holds | exact prpFp_holds | exact prpIfp_holds | exact prpIrp_holds
        | exact prpSymp_holds | exact prpAsyp_holds | exact prpTrp_holds | exact prpSpo1_holds
        | exact prpEqp1_holds | exact prpEqp2_holds | exact prpPdw_holds | exact prpInv1_holds
        | exact prpInv2_holds | exact prpNpa1_holds | exact prpNpa2_holds | exact clsThing_holds
        | exact clsNothing1_holds | exact clsNothing2_holds | exact clsCom_holds
        | exact clsSvf1_holds hS | exact clsSvf2_holds hS | exact clsAvf_holds hS
        | exact clsHv1_holds hS | exact clsHv2_holds hS | exact clsMaxc1_holds
        | exact clsMaxc2_holds | exact clsMaxqc1_holds | exact clsMaxqc2_holds
        | exact clsMaxqc3_holds | exact clsMaxqc4_holds | exact caxSco_holds
        | exact caxEqc1_holds | exact caxEqc2_holds | exact caxDw_holds | exact scmCls_holds
        | exact scmSco_holds | exact scmEqc1_holds | exact scmEqc2_holds | exact scmOp_holds
        | exact scmDp_holds | exact scmSpo_holds | exact scmEqp1_holds | exact scmEqp2_holds
        | exact scmDom1_holds | exact scmDom2_holds | exact scmRng1_holds | exact scmRng2_holds
        | exact scmHv_holds hS | exact scmSvf1_holds hS | exact scmSvf2_holds hS
        | exact scmAvf1_holds hS | exact scmAvf2_holds hS)
    | (obtain ⟨n, i, j, -, -, -, rfl⟩ := hr; first
        | exact eqDiff2_holds n i j | exact eqDiff3_holds n i j | exact prpAdp_holds n i j
        | exact caxAdc_holds n i j)
    | (obtain ⟨n, -, rfl⟩ := hr; first
        | exact prpSpo2_holds n | exact prpKey_holds n | exact clsInt1_holds hS n
        | exact clsInt2_holds hS n | exact clsOo_holds hS n | exact scmInt_holds hS n
        | exact scmUni_holds hS n)
    | (obtain ⟨n, i, -, -, rfl⟩ := hr; exact clsUni_holds hS n i)
    | (obtain ⟨ap, -, rfl⟩ := hr; exact prpAp_holds ap)
    | (obtain ⟨dt, -, rfl⟩ := hr; exact dtType1_holds dt)
    | (obtain ⟨lt, dt, v, h1, h2, h3, rfl⟩ := hr; first
        | exact dtType2_holds h1 h2 h3 | exact dtNotType_holds h1 h2 h3)
    | (obtain ⟨lt₁, lt₂, v, h1, h2, rfl⟩ := hr; exact dtEq_holds h1 h2)
    | (obtain ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩ := hr; exact dtDiff_holds h1 h2 h3)

/-- For a safe graph, `model D G` is a model of R. -/
theorem models_RLTheory (hS : Safe G = true) (ρ : Var → SD D.Val) :
    ∀ φ, RLTheory D φ → φ.sat (model D G) ρ := by
  rintro φ ⟨nm, r, hr, rfl⟩
  exact (Rule.sat_toFormula r _ ρ).2 (rules_hold hS nm r hr)

/-- The value of a term once blank nodes denote themselves. -/
theorem nodeVal_self (n : Node) :
    (model D G).nodeVal (fun b => .node (.bnode b)) n = cst D n := by
  cases n <;> rfl

theorem pk_type_eq {i : IRI} (h : predKind i = .type) : i = .rdf "type" := by
  unfold predKind at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · assumption
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h <;> cases h

/-- A safe graph holds in its structure. -/
theorem graph_holds (hS : Safe G = true) :
    (model D G).GraphHolds (fun b => .node (.bnode b)) G := by
  intro t ht
  rw [nodeVal_self, nodeVal_self, nodeVal_self]
  have hs := safe_mem hS ht
  change T D G (cst D t.s) (cst D t.p) (cst D t.o)
  cases hp : t.p with
  | bnode b => trivial
  | lit lt => exact freePred_T (n := .lit lt) rfl _ _
  | iri i =>
    simp only [cst_iri]
    simp only [tripleSafe, hp] at hs
    cases hk : predKind i
    case same => simp only [hk, beq_iff_eq] at hs; simp only [T, hk]; rw [hs]
    case diff => simp [hk] at hs
    case type =>
      simp only [T, hk]
      cases ho : t.o with
      | bnode b => trivial
      | lit lt => exact freeNode_typeOK (n := .lit lt) rfl _
      | iri j =>
        simp only [hk, ho] at hs
        simp only [cst_iri, typeOK]
        cases hj : typeKind j
        case none => simp [hj] at hs
        case dt => simp [hj] at hs
        case syn => exact ⟨t, ht, rfl, by rw [hp, pk_type_eq hk]; rfl, by rw [ho]; rfl⟩
        case all => trivial
    case sco =>
      simp only [hk] at hs; simp only [T, hk]
      intro x _; exact freeNode_typeOK hs x
    case eqc =>
      simp only [hk, Bool.and_eq_true] at hs; simp only [T, hk]
      exact fun x => ⟨fun _ => freeNode_typeOK hs.2 x, fun _ => freeNode_typeOK hs.1 x⟩
    case idp => simp only [hk, beq_iff_eq] at hs; simp only [T, hk]; rw [hs]
    case none => simp [hk] at hs
    case syn => simp only [T, hk]; exact ⟨t, ht, rfl, by rw [hp]; rfl, rfl⟩
    case free => simp only [T, hk]

/-- So FO(G) holds under the existential reading, ... -/
theorem FOex_holds (hS : Safe G = true) (ρ : Var → SD D.Val) : (FOex G).sat (model D G) ρ :=
  sat_FOex.2 ⟨_, graph_holds hS⟩

/-- ... and under the Skolem reading. -/
theorem FOsk_holds (hS : Safe G = true) (ρ : Var → SD D.Val) : (FOsk G).sat (model D G) ρ := by
  refine sat_FOsk.2 ?_
  have h := graph_holds (D := D) hS
  intro t ht
  have := h t ht
  have hv : ∀ n : Node, (model D G).nodeVal (fun b => (model D G).const (.bnode b)) n =
      (model D G).nodeVal (fun b => .node (.bnode b)) n := fun n => by cases n <;> rfl
  rw [hv, hv, hv]; exact this

theorem FO_holds (hS : Safe G = true) (rd : Reading) (ρ : Var → SD D.Val) :
    (rd.FO G).sat (model D G) ρ := by
  cases rd
  · exact FOex_holds hS ρ
  · exact FOsk_holds hS ρ

/-- The use of the structure: a formula false in it is not entailed by
FO(G) ∪ R, under either reading. -/
theorem not_entails (hS : Safe G = true) (rd : Reading) {φ : Formula}
    (hφ : ∀ ρ : Var → SD D.Val, ¬ φ.sat (model D G) ρ) :
    ¬ FOEntails ((RLTheory D).add (rd.FO G)) φ := by
  intro h
  let ρ : Var → SD D.Val := fun _ => .node (.bnode .header)
  apply hφ ρ
  apply h (model D G) ρ
  intro ψ hψ
  rcases hψ with rfl | hψ
  · exact FO_holds hS rd ρ
  · exact models_RLTheory hS ρ ψ hψ

/-- And R ∪ FO(G) is satisfiable. -/
theorem satisfiable (hS : Safe G = true) (rd : Reading) :
    ∃ (M : Structure) (ρ : Var → M.D), ∀ ψ, ((RLTheory D).add (rd.FO G)) ψ → ψ.sat M ρ :=
  ⟨model D G, fun _ => .node (.bnode .header), fun ψ hψ => by
    rcases hψ with rfl | hψ
    · exact FO_holds hS rd _
    · exact models_RLTheory hS _ ψ hψ⟩

end SafeModel
end Full
end OwlRlPr1
