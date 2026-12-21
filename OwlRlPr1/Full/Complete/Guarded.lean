import OwlRlPr1.Full.Complete.Lift

/-!
# Completeness of the guarded rule sets

`pr1RepairedGuarded_complete`: under `PR1RepairedGuardedHyp` and repair (e)
(`Ontology.FreshDatatypes`), if O1 entails O2 under the Direct Semantics,
then FO(RDF(O1)) ∪ R entails FO(RDF(O2)) for `RLTheoryGuarded`, the rules
with prp-key replaced by `prpKeyNamed`, for every datatype map and both
readings. `pr1RepairedGuardedXY_complete` is the same for
`RLTheoryGuardedXY`, whose guard is on `?x` and `?y` only. Repair (e) is the
only hypothesis added: Finding 8 refutes `PR1RepairedGuarded` without it
(`pr1RepairedGuarded_false_D8`).

The proof reads the term interpretation `Ctx.J` off a model `M` of the
guarded rules, as `complete` does, and lifts it (`Complete/Lift.lean`): NAMED
becomes the terms typed `owl:NamedIndividual` in `M`, and an IRI not so
typed denotes a fresh, isolated element. A key of O1 holds in the lift: two
elements of NAMED in the key class with the same key values are typed
`owl:NamedIndividual`, and so are the object-key values, so `prpKeyNamed`
fires on them. O1 declares its named individuals (`decl1`), so each of them
keeps its term and the other axioms of O1 hold as in `complete`. A PR1
assertion of O2 that holds in the lift holds in J (`unlift_pr1`), and is
read back as before.

Hoehndorf's lean-semantic-web rejects the `?x`/`?y` guard
(`defects/logic/repairs/owl-profiles.md`, line 66): "Rejected alternative 1:
guard prp-key with `T(?x, rdf:type, owl:NamedIndividual)` and the same for
?y. Named individuals need not be declared (Schneider), so the guard would
make the rules incomplete for PR1 and would change their RDF-Based
behaviour." When O1 declares its named individuals, as
`PR1RepairedGuardedHyp` requires, the incompleteness part of that claim is
false for both guards (`pr1RepairedGuardedXY_complete`,
`pr1RepairedGuarded_complete`). Without the declarations it is right: for
O1 = { Declaration( Class( C ) ), Declaration( ObjectProperty( p ) ),
HasKey( C ( p ) () ), ClassAssertion( C a ), ClassAssertion( C b ),
ObjectPropertyAssertion( p a c ), ObjectPropertyAssertion( p b c ) } and
O2 = { SameIndividual( a b ) }, O1 entails O2, while no rule derives a
triple typed `owl:NamedIndividual` from RDF(O1), so no guarded prp-key
fires. That witness is not mechanised here. The `?x`/`?y` guard fails the
other direction: Finding 1 refutes `PR1RepairedGuardedXY` by soundness.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Full
namespace Complete

open Pinned.Rules

/-! ## The guarded key rule in a structure -/

/-- prp-key guarded to named individuals, as an implication in `M`: the key
values at each position are typed `owl:NamedIndividual` or sit under a
property typed `owl:DatatypeProperty`, and the mask of the rule instance
records which. -/
theorem prpKeyNamed_ap {M : Structure}
    (h19 : ∀ mask : List Bool, mask ≠ [] → (Rules.prpKeyNamed mask).Holds M)
    {c u x y : M.D} {ps zs : List M.D} (hlen : zs.length = ps.length)
    (h1 : M.T c (cI M (.owl "hasKey")) u) (hL : ListSem M u ps)
    (hx : M.T x (cI M (.rdf "type")) c) (hy : M.T y (cI M (.rdf "type")) c)
    (hxN : M.T x (cI M (.rdf "type")) (cI M (.owl "NamedIndividual")))
    (hyN : M.T y (cI M (.rdf "type")) (cI M (.owl "NamedIndividual")))
    (hkey : ∀ k (hk : k < ps.length), M.T x ps[k] (zs[k]'(by omega)) ∧
      M.T y ps[k] (zs[k]'(by omega)) ∧
      (M.T (zs[k]'(by omega)) (cI M (.rdf "type")) (cI M (.owl "NamedIndividual")) ∨
        M.T ps[k] (cI M (.rdf "type")) (cI M (.owl "DatatypeProperty")))) :
    M.T x (cI M (.owl "sameAs")) y := by
  classical
  have hne := hL.ne_nil
  obtain ⟨mask, hml, hmk⟩ : ∃ mask : List Bool, mask.length = ps.length ∧
      ∀ k, k < ps.length → (mask.getD k true = true ↔
        M.T (zs.getD k x) (cI M (.rdf "type")) (cI M (.owl "NamedIndividual"))) :=
    ⟨(List.range ps.length).map fun k =>
        decide (M.T (zs.getD k x) (cI M (.rdf "type")) (cI M (.owl "NamedIndividual"))),
      by simp, fun k hk => by simp [List.getD_eq_getElem?_getD, hk]⟩
  have hmne : mask ≠ [] := by
    intro he
    rw [he] at hml
    cases ps with
    | nil => exact hne rfl
    | cons _ _ => simp at hml
  let σ : Var → M.D := fun
    | .v "c" => c | .v "u" => u | .v "x" => x | .v "y" => y
    | .i "p" (k + 1) => ps.getD k x | .i "z" (k + 1) => zs.getD k x
    | _ => x
  obtain ⟨τ, hτ⟩ := LIST_holds σ "L" (Rules.v "u") (Rules.idx "p" ps.length) trivial
    (noCell_idx _ _) (by rw [idx_eval σ "p" ps x (fun _ => rfl)]; exact hL)
  have hget : ∀ k (hk : k < ps.length), ps.getD k x = ps[k] ∧ zs.getD k x = zs[k]'(by omega) :=
    fun k hk => ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk],
      by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < zs.length by omega)]⟩
  refine h19 mask hmne (withCells σ "L" τ) ?_ _ (List.mem_singleton_self _)
  intro a ha
  simp only [Rules.prpKeyNamed, hml, Rules.prpKey, Rules.keyAtoms, Rules.keyGuards,
    List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.cons_append,
    List.nil_append, List.append_assoc] at ha
  rcases ha with rfl | ha | rfl | ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩ | rfl | rfl | ⟨k, hk, rfl⟩
  · exact h1
  · exact hτ a ha
  · exact hx
  · show M.T x (ps.getD k x) (zs.getD k x)
    rw [(hget k hk).1, (hget k hk).2]; exact (hkey k hk).1
  · exact hy
  · show M.T y (ps.getD k x) (zs.getD k x)
    rw [(hget k hk).1, (hget k hk).2]; exact (hkey k hk).2.1
  · exact hxN
  · exact hyN
  · by_cases hm : mask.getD k true = true
    · rw [if_pos hm]
      show M.T (zs.getD k x) _ _
      exact (hmk k hk).1 hm
    · rw [if_neg hm]
      show M.T (ps.getD k x) _ _
      have hn : ¬ M.T (zs.getD k x) (cI M (.rdf "type")) (cI M (.owl "NamedIndividual")) :=
        fun h' => hm ((hmk k hk).2 h')
      rw [(hget k hk).2] at hn
      rw [(hget k hk).1]
      exact (hkey k hk).2.2.resolve_left hn

/-! ## The rules other than prp-key -/

/-- Tables 4-7 without prp-key, from the instances of the other rules. -/
theorem rules47K_of {D : DatatypeMap} {M : Structure}
    (h : ∀ (nm : RuleName) (r : Rule), nm ≠ .prpKey → nm.Inst D r → r.Holds M) :
    T4 M ∧ T5K M ∧ T6 M ∧ T7 M :=
  ⟨⟨h .eqRef _ (by decide) rfl, h .eqSym _ (by decide) rfl, h .eqTrans _ (by decide) rfl,
     h .eqRepS _ (by decide) rfl, h .eqRepP _ (by decide) rfl, h .eqRepO _ (by decide) rfl,
     h .eqDiff1 _ (by decide) rfl,
     fun n i j hi hij hjn => h .eqDiff2 _ (by decide) ⟨n, i, j, hi, hij, hjn, rfl⟩,
     fun n i j hi hij hjn => h .eqDiff3 _ (by decide) ⟨n, i, j, hi, hij, hjn, rfl⟩⟩,
   ⟨fun ap hap => h .prpAp _ (by decide) ⟨ap, hap, rfl⟩, h .prpDom _ (by decide) rfl,
     h .prpRng _ (by decide) rfl, h .prpFp _ (by decide) rfl, h .prpIfp _ (by decide) rfl,
     h .prpIrp _ (by decide) rfl, h .prpSymp _ (by decide) rfl, h .prpAsyp _ (by decide) rfl,
     h .prpTrp _ (by decide) rfl, h .prpSpo1 _ (by decide) rfl,
     fun n hn => h .prpSpo2 _ (by decide) ⟨n, hn, rfl⟩, h .prpEqp1 _ (by decide) rfl,
     h .prpEqp2 _ (by decide) rfl, h .prpPdw _ (by decide) rfl,
     fun n i j hi hij hjn => h .prpAdp _ (by decide) ⟨n, i, j, hi, hij, hjn, rfl⟩,
     h .prpInv1 _ (by decide) rfl, h .prpInv2 _ (by decide) rfl,
     h .prpNpa1 _ (by decide) rfl, h .prpNpa2 _ (by decide) rfl⟩,
   ⟨h .clsThing _ (by decide) rfl, h .clsNothing1 _ (by decide) rfl,
     h .clsNothing2 _ (by decide) rfl,
     fun n hn => h .clsInt1 _ (by decide) ⟨n, hn, rfl⟩,
     fun n hn => h .clsInt2 _ (by decide) ⟨n, hn, rfl⟩,
     fun n i hi hin => h .clsUni _ (by decide) ⟨n, i, hi, hin, rfl⟩, h .clsCom _ (by decide) rfl,
     h .clsSvf1 _ (by decide) rfl, h .clsSvf2 _ (by decide) rfl, h .clsAvf _ (by decide) rfl,
     h .clsHv1 _ (by decide) rfl, h .clsHv2 _ (by decide) rfl, h .clsMaxc1 _ (by decide) rfl,
     h .clsMaxc2 _ (by decide) rfl, h .clsMaxqc1 _ (by decide) rfl,
     h .clsMaxqc2 _ (by decide) rfl, h .clsMaxqc3 _ (by decide) rfl,
     h .clsMaxqc4 _ (by decide) rfl, fun n hn => h .clsOo _ (by decide) ⟨n, hn, rfl⟩⟩,
   ⟨h .caxSco _ (by decide) rfl, h .caxEqc1 _ (by decide) rfl, h .caxEqc2 _ (by decide) rfl,
     h .caxDw _ (by decide) rfl,
     fun n i j hi hij hjn => h .caxAdc _ (by decide) ⟨n, i, j, hi, hij, hjn, rfl⟩⟩⟩

/-- The datatype rules for every literal, from their instances. -/
theorem dtAll_of {D : DatatypeMap} {M : Structure}
    (h : ∀ (nm : RuleName) (r : Rule), nm ≠ .prpKey → nm.Inst D r → r.Holds M) :
    DtOn D (fun _ => True) M :=
  ⟨fun lt dt v _ h1 h2 h3 => h .dtType2 _ (by decide) ⟨lt, dt, v, h1, h2, h3, rfl⟩,
   fun lt₁ lt₂ v _ _ h1 h2 => h .dtEq _ (by decide) ⟨lt₁, lt₂, v, h1, h2, rfl⟩,
   fun lt₁ lt₂ v₁ v₂ _ _ h1 h2 h3 => h .dtDiff _ (by decide) ⟨lt₁, lt₂, v₁, v₂, h1, h2, h3, rfl⟩,
   fun lt dt v _ h1 h2 h3 => h .dtNotType _ (by decide) ⟨lt, dt, v, h1, h2, h3, rfl⟩⟩

/-! ## The lifted term interpretation -/

namespace Ctx
variable {D : DatatypeMap} (K : Ctx D)

/-- `T(n, rdf:type, owl:NamedIndividual)` holds in `M`. -/
def NI (n : Node) : Prop := K.T n R.rdfType (R.owl "NamedIndividual")

theorem NI_resp {n m : Node} (h : K.rel n m) : K.NI n = K.NI m := propext (K.rel_s_iff h)

/-- NAMED of the lift: the elements whose terms are typed
`owl:NamedIndividual`. -/
def nmJ : K.J.Obj → Prop := Quotient.lift K.NI (fun _ _ h => K.NI_resp h)

@[simp] theorem nmJ_q (n : Node) : K.nmJ (K.q n) ↔ K.NI n := Iff.rfl

/-- The IRIs that keep their terms: those typed `owl:NamedIndividual`. -/
def keep (a : IRI) : Prop := K.NI (.iri a)

theorem keep_nmJ (a : IRI) (h : K.keep a) : K.nmJ (K.J.ind (.named a)) := h

/-- J with a fresh element for every IRI not typed `owl:NamedIndividual` in
`M`, and NAMED the typed terms. -/
noncomputable abbrev Jg : Interp D := lift K.J K.nmJ K.keep K.keep_nmJ

/-- A key holds in J for the elements of `nmJ`, when `M` satisfies the
guarded prp-key. -/
theorem key_nm (h19 : ∀ mask : List Bool, mask ≠ [] → (Rules.prpKeyNamed mask).Holds K.M)
    {CE : ClassExpr} {ops : List OPE} {dps : List IRI} {k : Nat}
    (h : K.AxOK (.hasKey CE ops dps) k) :
    ∀ x y, CE.ext K.J x → K.nmJ x → CE.ext K.J y → K.nmJ y →
      (∀ P ∈ ops, ∃ z, K.J.ope P x z ∧ K.J.ope P y z ∧ K.nmJ z) →
      (∀ P ∈ dps, ∃ w, K.J.dp P x w ∧ K.J.dp P y w) → x = y := by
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
  intro x y hx hxn hy hyn hops hdps
  obtain ⟨n, rfl⟩ := K.q_surj x
  obtain ⟨m, rfl⟩ := K.q_surj y
  have hxT := K.ce_sub CE [1, k] hrl hwf.1.1.1 g hc n hx
  have hyT := K.ce_sub CE [1, k] hrl hwf.1.1.1 g hc m hy
  obtain ⟨zs, hzl, hz⟩ := list_choice (fun (e : Node × Graph) (z : Node) =>
      K.T n e.1 z ∧ K.T m e.1 z ∧ (K.NI z ∨ K.T e.1 R.rdfType (R.owl "DatatypeProperty")))
    (mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph)))) (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hi' : i < ops.length := by omega
        obtain ⟨z, hz₁, hz₂, hz₃⟩ := hops ops[i] (List.getElem_mem hi')
        obtain ⟨z', rfl⟩ := K.q_surj z
        rw [K.ope_elem_iff (fun e he => hall e (List.mem_append.2 (Or.inl he))) hgo i hi' hi]
          at hz₁ hz₂
        exact ⟨z', hz₁, hz₂, Or.inl hz₃⟩
      · simp only [List.mem_map] at he
        obtain ⟨P, hP, rfl⟩ := he
        obtain ⟨w, hw₁, hw₂⟩ := hdps P hP
        obtain ⟨lt, v, rfl, hL, hv, hlt⟩ := K.dp_cases (hgd P hP) hw₁
        exact ⟨.lit lt, hlt, (K.dp_lit_iff (hgd P hP) hL hv m).1 hw₂, Or.inr (hgd P hP).2.2⟩)
  refine K.q_eq.2 (Or.inr (prpKeyNamed_ap h19 (zs := zs.map K.val) (by simp [hzl]) hk hL hxT hyT
    hxn hyn ?_))
  intro i hi
  simp only [List.getElem_map]
  have hi' : i < (mapIdx OPE.toRDF [0, k] 0 ops ++ dps.map (fun P => (Node.iri P, ([] : Graph)))).length := by
    simpa using hi
  exact hz i hi' (by omega)

/-- A key of O1 holds in the lift. -/
theorem sat_hasKey_lift (h19 : ∀ mask : List Bool, mask ≠ [] → (Rules.prpKeyNamed mask).Holds K.M)
    {CE : ClassExpr} {ops : List OPE} {dps : List IRI} {k : Nat}
    (h : K.AxOK (.hasKey CE ops dps) k)
    (hok : ∀ u ∈ (Axiom.hasKey CE ops dps).uses, Ok K.keep u) :
    K.Jg.sat (.hasKey CE ops dps) := by
  have hrl := h.rl; have hwf := h.wf
  simp only [Axiom.isRL] at hrl
  simp only [Axiom.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hCE : ∀ u ∈ CE.uses, Ok K.keep u := fun u hu => hok u (by simp [Axiom.uses, hu])
  have hgo : ∀ P ∈ ops, K.GoodOP P.name := K.goodOP_of_flatMap h (Ps := ops)
    (fun u hu => by simp only [Axiom.uses, List.mem_append]; exact Or.inl (Or.inr hu))
  intro x y hx hxn hy hyn hops hdps
  cases x with
  | inr e => exact absurd hx (sub_inr K.J K.nmJ K.keep K.keep_nmJ CE hrl hwf.1.1.1 hCE e)
  | inl x =>
    cases y with
    | inr e => exact absurd hy (sub_inr K.J K.nmJ K.keep K.keep_nmJ CE hrl hwf.1.1.1 hCE e)
    | inl y =>
      refine congrArg Sum.inl (K.key_nm h19 h x y
        ((ext_inl K.J K.nmJ K.keep K.keep_nmJ CE hCE x).1 hx) hxn
        ((ext_inl K.J K.nmJ K.keep K.keep_nmJ CE hCE y).1 hy) hyn ?_ ?_)
      · intro P hP
        obtain ⟨z, hz₁, hz₂, hz₃⟩ := hops P hP
        obtain ⟨x', z', hx', hz', h₁⟩ :=
          lift_ope_cases K.J K.nmJ K.keep K.keep_nmJ (hgo P hP).1 hz₁
        obtain ⟨y', z'', hy', hz'', h₂⟩ :=
          lift_ope_cases K.J K.nmJ K.keep K.keep_nmJ (hgo P hP).1 hz₂
        subst hz'
        cases Sum.inl.inj hx'
        cases Sum.inl.inj hy'
        cases Sum.inl.inj hz''
        exact ⟨z', h₁, h₂, hz₃⟩
      · intro P hP
        obtain ⟨w, hw₁, hw₂⟩ := hdps P hP
        exact ⟨w, hw₁, hw₂⟩

/-- The uses of an axiom of O1 are `Ok` for the lift: O1 declares its named
individuals, and RL excludes the top and bottom properties. -/
theorem ok_of_mem {O1 : Ontology} (hG : K.Holds (RDF O1)) (grammar1 : O1.RLGrammar)
    (decl1 : O1.DeclaresIndividuals) {a : AnnAxiom} (ha : a ∈ O1.axioms) :
    ∀ u ∈ a.ax.uses, Ok K.keep u := by
  intro u hu
  have hU : u ∈ O1.axiomUses := List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hu⟩
  have hU' : u ∈ O1.uses := List.mem_append_left _ hU
  refine ⟨fun hk => ?_, grammar1.2.1 u hU'⟩
  have hd := decl1 u hU hk
  obtain ⟨i, kd⟩ := u
  simp only at hk; subst hk
  simp only [Ontology.decls, List.mem_flatMap] at hd
  obtain ⟨ax, hax', hm⟩ := hd
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hax'
  cases hbx : b.ax with
  | declaration e =>
    rw [hbx] at hm
    simp only [List.mem_singleton] at hm
    cases e with
    | namedIndividual i' =>
      simp only [Entity.use, Prod.mk.injEq, and_true] at hm
      subst hm
      obtain ⟨k, hk⟩ := rdf_mem_of_axiom (O := O1) hb
      rw [hbx] at hk
      exact hG ⟨.iri i, R.rdfType, R.owl "NamedIndividual"⟩
        (hk _ (by simp [Axiom.toRDF, Entity.toRDF]))
    | _ => simp [Entity.use] at hm
  | _ => rw [hbx] at hm; simp at hm

theorem reinterp_Jg : K.Jg.reinterp (fun x => .inl (K.q (.bnode (.anon x)))) = K.Jg := by
  unfold Interp.reinterp
  congr

/-- The lift is a model of O1, for an OWL 2 RL ontology O1 that declares its
named individuals and whose triples hold in `M`, when `M` satisfies the
guarded prp-key. -/
theorem jg_model {O1 : Ontology} (hdtx : K.dtx = dtxOf D O1) (hG : K.Holds (RDF O1))
    (hlits : ∀ lt ∈ (RDF O1).lits, K.L lt) (wf1 : O1.WellFormed) (grammar1 : O1.RLGrammar)
    (typing1 : O1.Typing) (dtr1 : O1.DatatypeRestrictions) (map1 : O1.OverMap D)
    (fresh1 : O1.FreshDatatypes D) (decl1 : O1.DeclaresIndividuals)
    (hq : ∀ ax ∈ O1.axs, K.QD ax.hasQDataMax)
    (h19 : ∀ mask : List Bool, mask ≠ [] → (Rules.prpKeyNamed mask).Holds K.M) :
    IsModel K.Jg O1 := by
  have hsat : ∀ ax ∈ O1.axs, K.Jg.sat ax := by
    intro ax hax
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hax
    have hok := K.ok_of_mem hG grammar1 decl1 ha
    by_cases hk : ∃ CE ops dps, a.ax = .hasKey CE ops dps
    · obtain ⟨CE, ops, dps, hae⟩ := hk
      obtain ⟨k, hokk⟩ := K.axOK_of_mem hG hlits wf1 grammar1 typing1 map1 fresh1 hq ha
      rw [hae] at hokk hok ⊢
      exact K.sat_hasKey_lift h19 hokk hok
    · have hnk : ∀ CE ops dps, a.ax ≠ .hasKey CE ops dps := fun CE ops dps h => hk ⟨CE, ops, dps, h⟩
      exact sat_lift K.J K.nmJ K.keep K.keep_nmJ (grammar1.1 a ha) (wf1 a ha) hok hnk
        (K.sat_of_mem hdtx hG hlits wf1 grammar1 typing1 dtr1 map1 fresh1 hq a.ax hax hnk)
  exact ⟨fun x => .inl (K.q (.bnode (.anon x))), by rw [K.reinterp_Jg]; exact hsat⟩

/-- FO(RDF(O2)) holds in `M` when every PR1 assertion of O2 holds in J, for
O2 with repairs (c) and (d). -/
theorem foex_of_assertions {O1 O2 : Ontology} (hG : K.Holds (RDF O1)) (rl2 : O2.InRL)
    (map2 : O2.OverMap D) (imports2 : O2.NoImports) (o2 : O2.RepairedO2)
    (hL2 : ∀ lt ∈ (RDF O2).lits, K.L lt) (f : NodeID → K.J.Obj)
    (hsat : ∀ ax ∈ O2.axs, ax.isPR1Assertion = true → (K.J.reinterp f).sat ax)
    (ρ : Var → K.M.D) : (FOex (RDF O2)).sat K.M ρ := by
  have hfacts : ∀ a ∈ O2.axioms, a.ax.isPR1Assertion = true → ∀ k, _ :=
    fun a ha hpr k => K.o2_assertion f hpr (rl2.2.1.1 a ha) (rl2.1 a ha)
      (fun u hu hk => rl2.2.1.2.1 u (List.mem_append_left _
        (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hu⟩)) hk)
      (fun lt hlt => ⟨map2.1 lt
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_append_left _ hlt⟩)),
        hL2 lt (lit_mem_rdf ha hlt)⟩)
      (hsat a.ax (List.mem_map.2 ⟨a, ha, rfl⟩) hpr) k
  let h₁ : Node := match O1.header with
    | some (i, _) => .iri i
    | none => .bnode .header
  have hhdr : K.T h₁ R.rdfType (R.owl "Ontology") :=
    hG ⟨h₁, R.rdfType, R.owl "Ontology"⟩ (List.mem_append_left _ (List.mem_cons_self ..))
  let β' : BNode → K.M.D := fun b => if b = .header then K.val h₁ else K.β b
  refine sat_FOex.2 ⟨β', ?_⟩
  intro t ht
  simp only [RDF, List.mem_append] at ht
  rcases ht with ht | ht
  · have hh : O2.headerRDF = [⟨.bnode .header, R.rdfType, R.owl "Ontology"⟩] := by
      have h2 := o2.2
      have h3 : O2.imports = [] := imports2
      simp [Ontology.headerRDF, h2.1, h2.2, h3, Annotation.toRDFL]
    rw [hh, List.mem_singleton] at ht
    subst ht
    show K.M.T (β' .header) _ _
    simp only [β', if_true]
    exact hhdr
  · obtain ⟨a, ha, k, hk⟩ := axiomsRDF_cases _ _ _ ht
    obtain ⟨hanns, hrep⟩ := o2.1 a ha
    rw [AnnAxiom.toRDF_of_nil a k hanns] at hk
    simp only [Ontology.repairedO2Axiom, Bool.or_eq_true] at hrep
    rcases hrep with hpr | hdecl
    · exact (hfacts a ha hpr k).1 β' t hk
    · cases hax : a.ax with
      | declaration e =>
        rw [hax] at hdecl hk
        simp only [Axiom.toRDF, List.append_nil, List.mem_singleton] at hk
        subst hk
        have huse : ∃ b ∈ O2.axioms, b.ax.isPR1Assertion = true ∧ e.use ∈ b.ax.uses := by
          cases e <;> simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
            Bool.false_and, reduceCtorEq, Bool.true_and] at hdecl <;>
            first
            | (obtain ⟨b, hb, hpr, hu⟩ := hdecl
               obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
               exact ⟨b', hb', hpr, hu⟩)
            | exact absurd hdecl (by simp)
        obtain ⟨b, hb, hpr, hu⟩ := huse
        have hf := hfacts b hb hpr 0
        cases e with
        | cls C => exact hf.2.1 C hu
        | objectProperty P => exact hf.2.2.1 P hu
        | dataProperty P => exact hf.2.2.2 P hu
        | datatype _ => simp at hdecl
        | annotationProperty _ => simp at hdecl
        | namedIndividual _ => simp at hdecl
      | _ => rw [hax] at hdecl; simp at hdecl

end Ctx

/-! ## The theorems -/

/-- Completeness for any rule set whose models satisfy the rules other than
prp-key and the guarded prp-key, under `PR1RepairedGuardedHyp` and repair
(e). -/
theorem complete_guarded_gen (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology) (Rs : Theory)
    (hRs : ∀ (M : Structure) (ρ : Var → M.D), (∀ φ, Rs φ → φ.sat M ρ) →
      (∀ (nm : RuleName) (r : Rule), nm ≠ .prpKey → nm.Inst D r → r.Holds M) ∧
      ∀ mask : List Bool, mask ≠ [] → (Rules.prpKeyNamed mask).Holds M)
    (h : PR1RepairedGuardedHyp D O1 O2) (fresh1 : O1.FreshDatatypes D)
    (hE : DEntails D O1 O2) : FOEntails (Rs.add (rd.FO (RDF O1))) (FOex (RDF O2)) := by
  intro M ρ hΓ
  obtain ⟨hI, h19⟩ := hRs M ρ (fun φ hφ => hΓ φ (Or.inr hφ))
  have hF : (FOex (RDF O1)).sat M ρ := by
    have := hΓ _ (Or.inl rfl)
    cases rd
    · exact this
    · exact FOsk_imp_FOex M ρ this
  obtain ⟨β, hβ⟩ := sat_FOex.1 hF
  let K : Ctx D := ⟨M, β, rules47K_of hI, fun _ => True, dtAll_of hI, dtxOf D O1⟩
  have hG : K.Holds (RDF O1) := hβ
  have hM1 : IsModel K.Jg O1 := K.jg_model rfl hG (fun _ _ => trivial) h.rl1.1 h.rl1.2.1
    h.rl1.2.2.1 h.rl1.2.2.2.2.1 h.map1 fresh1 h.decl1 (fun ax hax => Or.inl (h.noQDMax1 ax hax))
    h19
  obtain ⟨f', hf'⟩ := hE K.Jg hM1
  exact K.foex_of_assertions hG h.rl2 h.map2 h.imports2 h.o2 (fun _ _ => trivial)
    (fun x => K.q (.bnode (.anon x)))
    (fun ax hax hpr => unlift_pr1 K.J K.nmJ K.keep K.keep_nmJ hpr f' _ (hf' ax hax)) ρ

/-- **Completeness of the guarded rule set.** Under `PR1RepairedGuardedHyp`
and repair (e), if O1 entails O2 under the Direct Semantics, then
FO(RDF(O1)) ∪ R entails FO(RDF(O2)) with prp-key replaced by `prpKeyNamed`,
for every datatype map and both readings. -/
theorem pr1RepairedGuarded_complete (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1RepairedGuardedHyp D O1 O2) (fresh1 : O1.FreshDatatypes D) :
    DEntails D O1 O2 → FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_guarded_gen D rd O1 O2 _ (fun M ρ hM =>
    ⟨fun nm r hne hr => (Rule.sat_toFormula r M ρ).1 (hM _ (Or.inl ⟨nm, r, hne, hr, rfl⟩)),
     fun mask hm => (Rule.sat_toFormula _ M ρ).1 (hM _ (Or.inr ⟨mask, hm, rfl⟩))⟩) h fresh1

/-- **Completeness with the guard on `?x` and `?y` only**: the guard
lean-semantic-web rejects as incomplete is complete when O1 declares its
named individuals. -/
theorem pr1RepairedGuardedXY_complete (D : DatatypeMap) (rd : Reading) (O1 O2 : Ontology)
    (h : PR1RepairedGuardedHyp D O1 O2) (fresh1 : O1.FreshDatatypes D) :
    DEntails D O1 O2 → FOEntails ((RLTheoryGuardedXY D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  complete_guarded_gen D rd O1 O2 _ (fun M ρ hM =>
    ⟨fun nm r hne hr => (Rule.sat_toFormula r M ρ).1 (hM _ (Or.inl ⟨nm, r, hne, hr, rfl⟩)),
     fun mask hm σ hb => by
      have hlen : 1 ≤ mask.length := by
        cases mask with
        | nil => exact absurd rfl hm
        | cons _ _ => simp
      exact (Rule.sat_toFormula _ M ρ).1 (hM _ (Or.inr ⟨mask.length, hlen, rfl⟩)) σ
        (fun a ha => hb a (List.mem_append_left _ ha))⟩) h fresh1

/-- `pr1RepairedGuarded_complete` when O1 has no `DatatypeDefinition`
axiom: then `PR1RepairedGuardedHyp` alone suffices. -/
theorem pr1RepairedGuarded_complete_of_noDatatypeDefinition (D : DatatypeMap) (rd : Reading)
    (O1 O2 : Ontology) (h : PR1RepairedGuardedHyp D O1 O2) (hdd : O1.definedDatatypes = []) :
    DEntails D O1 O2 → FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1))) (FOex (RDF O2)) :=
  pr1RepairedGuarded_complete D rd O1 O2 h fun DT hDT => by rw [hdd] at hDT; nomatch hDT

/-! ## A key entailment that only the guarded variant covers -/

namespace GuardedNV

def C : IRI := .user "C"
def p : IRI := .user "p"
def a : IRI := .user "a"
def b : IRI := .user "b"
def c : IRI := .user "c"

/-- O1k = { Declaration( Class( :C ) ) Declaration( ObjectProperty( :p ) )
Declaration( NamedIndividual( :a ) ) Declaration( NamedIndividual( :b ) )
Declaration( NamedIndividual( :c ) ) HasKey( :C ( :p ) () )
ClassAssertion( :C :a ) ClassAssertion( :C :b ) ClassAssertion( :C _:x )
ObjectPropertyAssertion( :p :a :c ) ObjectPropertyAssertion( :p :b :c )
ObjectPropertyAssertion( :p _:x :c ) }: the key merges `:a` and `:b`, and
the anonymous `_:x`, with the same key value, is not merged. -/
def O1k : Ontology := .ofAxioms
  [ .declaration (.cls C), .declaration (.objectProperty p),
    .declaration (.namedIndividual a), .declaration (.namedIndividual b),
    .declaration (.namedIndividual c),
    .hasKey (.cls C) [.op p] [],
    .classAssertion (.cls C) (.named a), .classAssertion (.cls C) (.named b),
    .classAssertion (.cls C) (.anon "x"),
    .objectPropertyAssertion (.op p) (.named a) (.named c),
    .objectPropertyAssertion (.op p) (.named b) (.named c),
    .objectPropertyAssertion (.op p) (.anon "x") (.named c) ]

/-- O2k = { SameIndividual( :a :b ) } -/
def O2k : Ontology := .ofAxioms [.sameIndividual [.named a, .named b]]

theorem k_overMap (D : DatatypeMap) {O : Ontology} (hl : O.lits = []) (hd : O.datatypes = []) :
    O.OverMap D :=
  ⟨fun _ h => (by rw [hl] at h; cases h), fun _ h => (by rw [hd] at h; cases h)⟩

theorem k_hyp (D : DatatypeMap) : PR1RepairedGuardedHyp D O1k O2k :=
  ⟨by decide, by decide, k_overMap D (by decide) (by decide), k_overMap D (by decide) (by decide),
    by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩

theorem k_fresh (D : DatatypeMap) : O1k.FreshDatatypes D := by
  intro DT hDT
  have : O1k.definedDatatypes = [] := by decide
  rw [this] at hDT
  nomatch hDT

/-- O1k has an anonymous individual, so repair (a) of `PR1RepairedHyp`
excludes it. -/
theorem k_not_anonFree : ¬ O1k.AnonFree := by decide

theorem k_dentails (D : DatatypeMap) : DEntails D O1k O2k := by
  intro I ⟨f, hf⟩
  have mem : ∀ ax, ax ∈ [Axiom.hasKey (.cls C) [.op p] [], .classAssertion (.cls C) (.named a),
      .classAssertion (.cls C) (.named b), .objectPropertyAssertion (.op p) (.named a) (.named c),
      .objectPropertyAssertion (.op p) (.named b) (.named c)] → ax ∈ O1k.axs := by
    intro ax hax
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl <;> simp [O1k, Ontology.axs_ofAxioms]
  have hk := hf _ (mem (.hasKey (.cls C) [.op p] []) (by simp))
  have hCa := hf _ (mem (.classAssertion (.cls C) (.named a)) (by simp))
  have hCb := hf _ (mem (.classAssertion (.cls C) (.named b)) (by simp))
  have hpa := hf _ (mem (.objectPropertyAssertion (.op p) (.named a) (.named c)) (by simp))
  have hpb := hf _ (mem (.objectPropertyAssertion (.op p) (.named b) (.named c)) (by simp))
  have hab : I.ind (.named a) = I.ind (.named b) :=
    hk _ _ hCa (I.named_ok a) hCb (I.named_ok b)
      (fun P hP => by
        simp only [List.mem_singleton] at hP
        subst hP
        exact ⟨_, hpa, hpb, I.named_ok c⟩)
      (fun P hP => nomatch hP)
  refine ⟨f, fun ax hax => ?_⟩
  simp only [O2k, Ontology.axs_ofAxioms, List.mem_singleton] at hax
  subst hax
  intro j k x y hj hk
  rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> simp at hj hk <;> subst hj hk
  · rfl
  · exact hab
  · exact hab.symm
  · rfl

/-- `pr1RepairedGuarded_complete` applies to O1k and O2k for every datatype
map and both readings. -/
theorem k_complete (D : DatatypeMap) (rd : Reading) :
    FOEntails ((RLTheoryGuarded D).add (rd.FO (RDF O1k))) (FOex (RDF O2k)) :=
  pr1RepairedGuarded_complete D rd O1k O2k (k_hyp D) (k_fresh D) (k_dentails D)

end GuardedNV

end Complete
end Full
end OwlRlPr1
