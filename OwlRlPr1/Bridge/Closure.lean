import OwlRlPr1.Bridge.Match
import OwlRlPr1.Bridge.LitTable

/-!
# The no side: a finite graph closed under the rules is a countermodel

`noCheck tab G1 G2 C` decides four things about a finite graph `C`:

* `C` contains every triple of `G1` (for PR1, `G1 = RDF(O1)`);
* `C` is closed under every rule instance of `RLTheoryOn D (G1 ++ G2)`, for
  every datatype map `D` that agrees with the literal table `tab`;
* no rule with a `false` head fires in `C` (part of the same check);
* some triple of `G2` without blank nodes is missing from `C`.

`noCheck_sound` proves that acceptance makes the Herbrand structure of `C` a
model of the rules and of FO(G1) under both readings, in which FO(G2) is
false; so FO(G1) ∪ R does not entail FO(G2).

The rules are checked instance by instance. Rules without a schema are
checked once (`fixedRules`). A rule with a `LIST[...]` is a family indexed
by the list length `n ≥ 1`; its body contains the expansion of the list,
which forces a chain of `n` `rdf:rest` triples in `C`. `walkBound` finds an
`F` such that `C` has no `rdf:rest` chain of `F` steps (it fails when the
`rdf:rest` triples of `C` contain a cycle), and then only the instances with
`n ≤ F` can fire, so those are the ones checked (`schemaRules`). The four
literal-ranging datatype rules are checked against the table (`dtCheck`).
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full Rules

/-! ## `rdf:rest` chains -/

def restN : Node := .iri (.rdf "rest")

/-- A chain of `k` `rdf:rest` steps from `z` in the graph. -/
def RestWalk (mem : Full.Triple → Bool) : Node → Nat → Prop
  | _, 0 => True
  | z, k + 1 => ∃ z', mem ⟨z, restN, z'⟩ = true ∧ RestWalk mem z' k

theorem RestWalk.prefix {mem : Full.Triple → Bool} :
    ∀ {z : Node} {k j : Nat}, RestWalk mem z k → j ≤ k → RestWalk mem z j
  | _, _, 0, _, _ => trivial
  | _, 0, _ + 1, _, hj => absurd hj (by omega)
  | _, _ + 1, _ + 1, ⟨z', hz, hw⟩, hj => ⟨z', hz, RestWalk.prefix hw (by omega)⟩

/-- The `rdf:rest` triples of a graph. -/
def restEdges (C : List Full.Triple) : List Full.Triple := C.filter fun t => t.p == restN

/-- The starts of the chains of `k` steps, `k ≥ 1`. -/
def layer (E : List Full.Triple) : Nat → List Node
  | 0 => []
  | 1 => E.map (·.s)
  | k + 2 => (E.filter fun e => (layer E (k + 1)).contains e.o).map (·.s)

theorem mem_layer {C : List Full.Triple} {mem : Full.Triple → Bool}
    (hmem : ∀ t, mem t = true → t ∈ C) :
    ∀ (k : Nat) (z : Node), 1 ≤ k → RestWalk mem z k → z ∈ layer (restEdges C) k
  | 0, _, h, _ => absurd h (by omega)
  | 1, z, _, ⟨z', hz, _⟩ => by
    simp only [layer, List.mem_map]
    exact ⟨_, List.mem_filter.2 ⟨hmem _ hz, by simp [restN]⟩, rfl⟩
  | k + 2, z, _, ⟨z', hz, hw⟩ => by
    have ih := mem_layer hmem (k + 1) z' (by omega) hw
    simp only [layer, List.mem_map, List.mem_filter]
    exact ⟨_, ⟨List.mem_filter.2 ⟨hmem _ hz, by simp [restN]⟩, by simpa using ih⟩, rfl⟩

/-- A length `F ≥ 1` with no chain of `F` steps, if there is one below the
number of `rdf:rest` triples plus two (there is unless they form a cycle). -/
def walkBound (C : List Full.Triple) : Option Nat :=
  let E := restEdges C
  (List.range (E.length + 2)).find? fun k => decide (1 ≤ k) && (layer E k).isEmpty

theorem walkBound_spec {C : List Full.Triple} {F : Nat} (h : walkBound C = some F) :
    1 ≤ F ∧ layer (restEdges C) F = [] := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
  exact this

theorem no_walk {C : List Full.Triple} {mem : Full.Triple → Bool}
    (hmem : ∀ t, mem t = true → t ∈ C) {F : Nat} (hF : walkBound C = some F)
    {z : Node} {k : Nat} (hk : F ≤ k) (hw : RestWalk mem z k) : False := by
  obtain ⟨h1, hl⟩ := walkBound_spec hF
  have := mem_layer hmem F z h1 (hw.prefix hk)
  rw [hl] at this; exact absurd this (List.not_mem_nil)

/-- The expansion of `LIST` forces a chain of `rdf:rest` steps as long as
the list. -/
theorem listGo_walk {mem : Full.Triple → Bool} {σ : Var → Node} (tag : String) :
    ∀ (es : List Term) (k : Nat) (h : Term), es ≠ [] →
      (∀ a ∈ listGo tag h k es, mem (groundA σ a) = true) → RestWalk mem (evalN σ h) es.length
  | [], _, _, hne, _ => absurd rfl hne
  | [_], _, h, _, hL => by
    refine ⟨evalN σ rdfNil, ?_, trivial⟩
    exact hL (tr h rdfRest rdfNil) (by simp [listGo])
  | e :: e' :: es, k, h, _, hL => by
    have hrest := hL (tr h rdfRest (.var (.cell tag k))) (by simp [listGo])
    have ih := listGo_walk tag (e' :: es) (k + 1) (.var (.cell tag k)) (by simp)
      (fun a ha => hL a (by simp only [listGo, List.mem_cons]; exact Or.inr (Or.inr ha)))
    exact ⟨_, hrest, ih⟩

theorem idx_ne_nil {s : String} {n : Nat} (h : 1 ≤ n) : idx s n ≠ [] := by
  cases n with
  | zero => omega
  | succ n => simp [idx, List.range_succ]

theorem idx_length (s : String) (n : Nat) : (idx s n).length = n := by simp [idx]

/-- A rule whose body contains `LIST[h, s_1, ..., s_n]` with `n ≥ F` holds
vacuously when there is no chain of `F` steps. -/
theorem holds_of_long_list {C : List Full.Triple} {mem : Full.Triple → Bool}
    (hmem : ∀ t, mem t = true → t ∈ C) {F : Nat} (hF : walkBound C = some F)
    {r : Rule} {h : Term} {s : String} {n : Nat} (hn : 1 ≤ n) (hFn : F ≤ n)
    (hsub : ∀ a ∈ LIST "L" h (idx s n), a ∈ r.body) : r.Holds (herb mem) := by
  intro σ hbody
  exfalso
  have hw := listGo_walk (σ := σ) (mem := mem) "L" (idx s n) 2 h (idx_ne_nil hn)
    (fun a ha => holds_herb.1 (hbody a (hsub a ha)))
  rw [idx_length] at hw
  exact no_walk hmem hF hFn hw

/-! ## The rule instances that are checked -/

/-- The rules without a schema, with prp-ap and dt-type1 for each of their
finitely many IRIs. -/
def fixedRules : List (RuleName × Rule) :=
  [(.eqRef, eqRef), (.eqSym, eqSym), (.eqTrans, eqTrans), (.eqRepS, eqRepS),
   (.eqRepP, eqRepP), (.eqRepO, eqRepO), (.eqDiff1, eqDiff1),
   (.prpDom, prpDom), (.prpRng, prpRng), (.prpFp, prpFp), (.prpIfp, prpIfp),
   (.prpIrp, prpIrp), (.prpSymp, prpSymp), (.prpAsyp, prpAsyp), (.prpTrp, prpTrp),
   (.prpSpo1, prpSpo1), (.prpEqp1, prpEqp1), (.prpEqp2, prpEqp2), (.prpPdw, prpPdw),
   (.prpInv1, prpInv1), (.prpInv2, prpInv2), (.prpNpa1, prpNpa1), (.prpNpa2, prpNpa2),
   (.clsThing, clsThing), (.clsNothing1, clsNothing1), (.clsNothing2, clsNothing2),
   (.clsCom, clsCom), (.clsSvf1, clsSvf1), (.clsSvf2, clsSvf2), (.clsAvf, clsAvf),
   (.clsHv1, clsHv1), (.clsHv2, clsHv2), (.clsMaxc1, clsMaxc1), (.clsMaxc2, clsMaxc2),
   (.clsMaxqc1, clsMaxqc1), (.clsMaxqc2, clsMaxqc2), (.clsMaxqc3, clsMaxqc3),
   (.clsMaxqc4, clsMaxqc4),
   (.caxSco, caxSco), (.caxEqc1, caxEqc1), (.caxEqc2, caxEqc2), (.caxDw, caxDw),
   (.scmCls, scmCls), (.scmSco, scmSco), (.scmEqc1, scmEqc1), (.scmEqc2, scmEqc2),
   (.scmOp, scmOp), (.scmDp, scmDp), (.scmSpo, scmSpo), (.scmEqp1, scmEqp1),
   (.scmEqp2, scmEqp2), (.scmDom1, scmDom1), (.scmDom2, scmDom2), (.scmRng1, scmRng1),
   (.scmRng2, scmRng2), (.scmHv, scmHv), (.scmSvf1, scmSvf1), (.scmSvf2, scmSvf2),
   (.scmAvf1, scmAvf1), (.scmAvf2, scmAvf2)] ++
  builtinAnnotationProperties.map (fun ap => (.prpAp, prpAp ap)) ++
  rlDatatypes.map (fun dt => (.dtType1, dtType1 dt))

/-- The pairs `1 ≤ i < j ≤ n`. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  ((List.range n).flatMap fun i => (List.range n).map fun j => (i + 1, j + 1)).filter
    fun p => decide (p.1 < p.2)

theorem mem_pairs {n i j : Nat} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n) : (i, j) ∈ pairs n := by
  simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  exact ⟨⟨i - 1, by omega, j - 1, by omega, by ext <;> simp <;> omega⟩, h2⟩

/-- The instances of the list rules for one list length `n`. -/
def schemaRules (n : Nat) : List (RuleName × Rule) :=
  [(.prpSpo2, prpSpo2 n), (.prpKey, prpKey n), (.clsInt1, clsInt1 n), (.clsInt2, clsInt2 n),
   (.clsOo, clsOo n), (.scmInt, scmInt n), (.scmUni, scmUni n)] ++
  (List.range n).map (fun i => (.clsUni, clsUni n (i + 1))) ++
  (pairs n).flatMap fun p =>
    [(.eqDiff2, eqDiff2 n p.1 p.2), (.eqDiff3, eqDiff3 n p.1 p.2),
     (.prpAdp, prpAdp n p.1 p.2), (.caxAdc, caxAdc n p.1 p.2)]

/-- Every instance checked for the bound `F`: list lengths 1 to `F`. -/
def instRules (F : Nat) : List (RuleName × Rule) :=
  fixedRules ++ (List.range F).flatMap fun k => schemaRules (k + 1)

/-- The structural rules (every rule but the four literal-ranging datatype
rules) hold in the graph. -/
def structCheck (I : Idx) : Bool :=
  match walkBound I.all with
  | none => false
  | some F => (instRules F).all fun p => ruleOK I p.2

/-! ## The literal-ranging datatype rules -/

def typeN : Node := .iri (.rdf "type")
def sameAsN : Node := .iri (.owl "sameAs")
def diffN : Node := .iri (.owl "differentFrom")

/-- dt-type2, dt-eq, dt-diff and dt-not-type for the literals `L`, read off
the table. Every literal of `L` and every RL datatype must be in the table. -/
def dtCheck (tab : LitTable) (mem : Full.Triple → Bool) (L : List Literal) : Bool :=
  L.all fun lt =>
    match tab.cls? lt with
    | none => false
    | some none => true
    | some (some k) =>
      (rlDatatypes.all fun dt =>
        match tab.ndt? dt with
        | none => false
        | some nd =>
          let inv := (dt == V.rdfsLiteral) || (nd && tab.inVS lt dt)
          let notin := nd && !tab.inVS lt dt
          (!inv || mem ⟨.lit lt, typeN, .iri dt⟩) && (!notin || !mem ⟨.lit lt, typeN, .iri dt⟩)) &&
      (L.all fun lt₂ =>
        match tab.cls? lt₂ with
        | some (some k₂) =>
          if k = k₂ then mem ⟨.lit lt, sameAsN, .lit lt₂⟩ else mem ⟨.lit lt, diffN, .lit lt₂⟩
        | _ => true)

section dt
variable {tab : LitTable} {D : DatatypeMap} {mem : Full.Triple → Bool} {L : List Literal}

theorem dtCheck_cls (h : dtCheck tab mem L = true) {lt : Literal} (hl : lt ∈ L) :
    ∃ c, tab.cls? lt = some c := by
  simp only [dtCheck, List.all_eq_true] at h
  have := h lt hl
  cases hc : tab.cls? lt with
  | none => rw [hc] at this; simp at this
  | some c => exact ⟨c, rfl⟩

theorem dtCheck_at (h : dtCheck tab mem L = true) {lt : Literal} (hl : lt ∈ L) {k : Nat}
    (hk : tab.cls? lt = some (some k)) :
    (∀ dt ∈ rlDatatypes, ∃ nd, tab.ndt? dt = some nd ∧
      ((dt = V.rdfsLiteral ∨ (nd = true ∧ tab.inVS lt dt = true)) → mem ⟨.lit lt, typeN, .iri dt⟩ = true) ∧
      ((nd = true ∧ tab.inVS lt dt = false) → mem ⟨.lit lt, typeN, .iri dt⟩ = false)) ∧
    (∀ lt₂ ∈ L, ∀ k₂, tab.cls? lt₂ = some (some k₂) →
      (k = k₂ → mem ⟨.lit lt, sameAsN, .lit lt₂⟩ = true) ∧
      (k ≠ k₂ → mem ⟨.lit lt, diffN, .lit lt₂⟩ = true)) := by
  simp only [dtCheck, List.all_eq_true] at h
  have := h lt hl
  rw [hk] at this
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  obtain ⟨hdt, hpair⟩ := this
  refine ⟨fun dt hdt' => ?_, fun lt₂ hl₂ k₂ hk₂ => ?_⟩
  · have := hdt dt hdt'
    cases hn : tab.ndt? dt with
    | none => rw [hn] at this; simp at this
    | some nd =>
      rw [hn] at this
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨nd, rfl, fun hin => ?_, fun hout => ?_⟩
      · rcases this.1 with h' | h'
        · exfalso
          rcases hin with rfl | ⟨rfl, hv⟩
          · simp at h'
          · simp [hv] at h'
        · exact h'
      · rcases this.2 with h' | h'
        · exfalso; obtain ⟨rfl, hv⟩ := hout; simp [hv] at h'
        · simpa using h'
  · have := hpair lt₂ hl₂
    rw [hk₂] at this
    simp only at this
    constructor
    · intro he; rw [if_pos he] at this; exact this
    · intro he; rw [if_neg he] at this; exact this

end dt

/-! ## Every rule instance holds -/

theorem fixed_holds {I : Idx} {F : Nat} (h : (instRules F).all (fun p => ruleOK I p.2) = true)
    (hI : I.OK) {nm : RuleName} {r : Rule} (hm : (nm, r) ∈ fixedRules) : r.Holds (herb I.mem) := by
  simp only [List.all_eq_true] at h
  exact ruleOK_holds hI (h (nm, r) (List.mem_append_left _ hm))

theorem schema_holds {I : Idx} {F : Nat} (h : (instRules F).all (fun p => ruleOK I p.2) = true)
    (hI : I.OK) {n : Nat} (hn : 1 ≤ n) (hnF : n ≤ F) {nm : RuleName} {r : Rule}
    (hm : (nm, r) ∈ schemaRules n) : r.Holds (herb I.mem) := by
  simp only [List.all_eq_true] at h
  apply ruleOK_holds hI (h (nm, r) (List.mem_append_right _ ?_))
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨n - 1, by omega, by rw [show n - 1 + 1 = n by omega]; exact hm⟩

theorem list_sub {h : Term} {es : List Term} {pre post : List Atom} :
    ∀ a ∈ LIST "L" h es, a ∈ pre ++ LIST "L" h es ++ post := by
  intro a ha; simp [ha]

/-- Every structural rule instance holds in an accepted graph. -/
theorem struct_holds {C : Graph} (hI : (Idx.build C).OK) (hs : structCheck (Idx.build C) = true)
    (D : DatatypeMap) {nm : RuleName} {r : Rule} (hd : nm ≠ .dtType2 ∧ nm ≠ .dtEq ∧ nm ≠ .dtDiff ∧
      nm ≠ .dtNotType) (hr : nm.Inst D r) : r.Holds (herb (Idx.build C).mem) := by
  have hmem : ∀ t, (Idx.build C).mem t = true → t ∈ (Idx.build C).all := fun t ht => (hI t ht).1
  unfold structCheck at hs
  split at hs
  · simp at hs
  rename_i F hF
  have fx : ∀ {nm r}, (nm, r) ∈ fixedRules → r.Holds (herb (Idx.build C).mem) :=
    fun hm => fixed_holds hs hI hm
  -- a list family instance: either checked, or vacuous
  have fam : ∀ {nm : RuleName} {r : Rule} {n : Nat} {h : Term} {s : String}, 1 ≤ n →
      (nm, r) ∈ schemaRules n → (∀ a ∈ LIST "L" h (idx s n), a ∈ r.body) →
      r.Holds (herb (Idx.build C).mem) := by
    intro nm r n h s hn hmk hsub
    by_cases hnF : n ≤ F
    · exact schema_holds hs hI hn hnF hmk
    · exact holds_of_long_list hmem hF hn (by omega) hsub
  have pr : ∀ {n i j : Nat} {nm : RuleName} {r : Rule}, 1 ≤ i → i < j → j ≤ n →
      (nm, r) ∈ [(.eqDiff2, eqDiff2 n i j), (.eqDiff3, eqDiff3 n i j),
        (.prpAdp, prpAdp n i j), (.caxAdc, caxAdc n i j)] → (nm, r) ∈ schemaRules n := by
    intro n i j nm r h1 h2 h3 hm
    simp only [schemaRules, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨(i, j), mem_pairs h1 h2 h3, hm⟩
  cases nm with
  | dtType2 => exact absurd rfl hd.1
  | dtEq => exact absurd rfl hd.2.1
  | dtDiff => exact absurd rfl hd.2.2.1
  | dtNotType => exact absurd rfl hd.2.2.2
  | eqRef => subst hr; exact fx (nm := .eqRef) (by simp [fixedRules])
  | eqSym => subst hr; exact fx (nm := .eqSym) (by simp [fixedRules])
  | eqTrans => subst hr; exact fx (nm := .eqTrans) (by simp [fixedRules])
  | eqRepS => subst hr; exact fx (nm := .eqRepS) (by simp [fixedRules])
  | eqRepP => subst hr; exact fx (nm := .eqRepP) (by simp [fixedRules])
  | eqRepO => subst hr; exact fx (nm := .eqRepO) (by simp [fixedRules])
  | eqDiff1 => subst hr; exact fx (nm := .eqDiff1) (by simp [fixedRules])
  | prpDom => subst hr; exact fx (nm := .prpDom) (by simp [fixedRules])
  | prpRng => subst hr; exact fx (nm := .prpRng) (by simp [fixedRules])
  | prpFp => subst hr; exact fx (nm := .prpFp) (by simp [fixedRules])
  | prpIfp => subst hr; exact fx (nm := .prpIfp) (by simp [fixedRules])
  | prpIrp => subst hr; exact fx (nm := .prpIrp) (by simp [fixedRules])
  | prpSymp => subst hr; exact fx (nm := .prpSymp) (by simp [fixedRules])
  | prpAsyp => subst hr; exact fx (nm := .prpAsyp) (by simp [fixedRules])
  | prpTrp => subst hr; exact fx (nm := .prpTrp) (by simp [fixedRules])
  | prpSpo1 => subst hr; exact fx (nm := .prpSpo1) (by simp [fixedRules])
  | prpEqp1 => subst hr; exact fx (nm := .prpEqp1) (by simp [fixedRules])
  | prpEqp2 => subst hr; exact fx (nm := .prpEqp2) (by simp [fixedRules])
  | prpPdw => subst hr; exact fx (nm := .prpPdw) (by simp [fixedRules])
  | prpInv1 => subst hr; exact fx (nm := .prpInv1) (by simp [fixedRules])
  | prpInv2 => subst hr; exact fx (nm := .prpInv2) (by simp [fixedRules])
  | prpNpa1 => subst hr; exact fx (nm := .prpNpa1) (by simp [fixedRules])
  | prpNpa2 => subst hr; exact fx (nm := .prpNpa2) (by simp [fixedRules])
  | clsThing => subst hr; exact fx (nm := .clsThing) (by simp [fixedRules])
  | clsNothing1 => subst hr; exact fx (nm := .clsNothing1) (by simp [fixedRules])
  | clsNothing2 => subst hr; exact fx (nm := .clsNothing2) (by simp [fixedRules])
  | clsCom => subst hr; exact fx (nm := .clsCom) (by simp [fixedRules])
  | clsSvf1 => subst hr; exact fx (nm := .clsSvf1) (by simp [fixedRules])
  | clsSvf2 => subst hr; exact fx (nm := .clsSvf2) (by simp [fixedRules])
  | clsAvf => subst hr; exact fx (nm := .clsAvf) (by simp [fixedRules])
  | clsHv1 => subst hr; exact fx (nm := .clsHv1) (by simp [fixedRules])
  | clsHv2 => subst hr; exact fx (nm := .clsHv2) (by simp [fixedRules])
  | clsMaxc1 => subst hr; exact fx (nm := .clsMaxc1) (by simp [fixedRules])
  | clsMaxc2 => subst hr; exact fx (nm := .clsMaxc2) (by simp [fixedRules])
  | clsMaxqc1 => subst hr; exact fx (nm := .clsMaxqc1) (by simp [fixedRules])
  | clsMaxqc2 => subst hr; exact fx (nm := .clsMaxqc2) (by simp [fixedRules])
  | clsMaxqc3 => subst hr; exact fx (nm := .clsMaxqc3) (by simp [fixedRules])
  | clsMaxqc4 => subst hr; exact fx (nm := .clsMaxqc4) (by simp [fixedRules])
  | caxSco => subst hr; exact fx (nm := .caxSco) (by simp [fixedRules])
  | caxEqc1 => subst hr; exact fx (nm := .caxEqc1) (by simp [fixedRules])
  | caxEqc2 => subst hr; exact fx (nm := .caxEqc2) (by simp [fixedRules])
  | caxDw => subst hr; exact fx (nm := .caxDw) (by simp [fixedRules])
  | scmCls => subst hr; exact fx (nm := .scmCls) (by simp [fixedRules])
  | scmSco => subst hr; exact fx (nm := .scmSco) (by simp [fixedRules])
  | scmEqc1 => subst hr; exact fx (nm := .scmEqc1) (by simp [fixedRules])
  | scmEqc2 => subst hr; exact fx (nm := .scmEqc2) (by simp [fixedRules])
  | scmOp => subst hr; exact fx (nm := .scmOp) (by simp [fixedRules])
  | scmDp => subst hr; exact fx (nm := .scmDp) (by simp [fixedRules])
  | scmSpo => subst hr; exact fx (nm := .scmSpo) (by simp [fixedRules])
  | scmEqp1 => subst hr; exact fx (nm := .scmEqp1) (by simp [fixedRules])
  | scmEqp2 => subst hr; exact fx (nm := .scmEqp2) (by simp [fixedRules])
  | scmDom1 => subst hr; exact fx (nm := .scmDom1) (by simp [fixedRules])
  | scmDom2 => subst hr; exact fx (nm := .scmDom2) (by simp [fixedRules])
  | scmRng1 => subst hr; exact fx (nm := .scmRng1) (by simp [fixedRules])
  | scmRng2 => subst hr; exact fx (nm := .scmRng2) (by simp [fixedRules])
  | scmHv => subst hr; exact fx (nm := .scmHv) (by simp [fixedRules])
  | scmSvf1 => subst hr; exact fx (nm := .scmSvf1) (by simp [fixedRules])
  | scmSvf2 => subst hr; exact fx (nm := .scmSvf2) (by simp [fixedRules])
  | scmAvf1 => subst hr; exact fx (nm := .scmAvf1) (by simp [fixedRules])
  | scmAvf2 => subst hr; exact fx (nm := .scmAvf2) (by simp [fixedRules])
  | prpAp =>
    obtain ⟨ap, hap, rfl⟩ := hr
    exact fx (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨ap, hap, rfl⟩)))
  | dtType1 =>
    obtain ⟨dt, hdt, rfl⟩ := hr
    exact fx (List.mem_append_right _ (List.mem_map.2 ⟨dt, hdt, rfl⟩))
  | prpSpo2 =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .prpSpo2) (s := "p") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [prpSpo2, List.mem_append]; exact Or.inl (Or.inr ha))
  | prpKey =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .prpKey) (s := "p") (h := v "u") hn (by simp [schemaRules])
      (fun a ha => by simp only [prpKey, List.mem_append, List.mem_cons]; simp [ha])
  | clsInt1 =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .clsInt1) (s := "c") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [clsInt1, List.mem_append]; exact Or.inl (Or.inr ha))
  | clsInt2 =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .clsInt2) (s := "c") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [clsInt2, List.mem_append]; exact Or.inl (Or.inr ha))
  | clsOo =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .clsOo) (s := "y") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [clsOo, List.mem_append]; exact Or.inr ha)
  | scmInt =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .scmInt) (s := "c") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [scmInt, List.mem_append]; exact Or.inr ha)
  | scmUni =>
    obtain ⟨n, hn, rfl⟩ := hr
    exact fam (nm := .scmUni) (s := "c") (h := v "x") hn (by simp [schemaRules])
      (fun a ha => by simp only [scmUni, List.mem_append]; exact Or.inr ha)
  | clsUni =>
    obtain ⟨n, i, hi1, hin, rfl⟩ := hr
    have hn : 1 ≤ n := by omega
    exact fam (nm := .clsUni) (s := "c") (h := v "x") hn
      (by
        simp only [schemaRules, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩))
      (fun a ha => by simp only [clsUni, List.mem_append]; exact Or.inl (Or.inr ha))
  | eqDiff2 =>
    obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr
    exact fam (nm := .eqDiff2) (s := "z") (h := v "y") (by omega) (pr h1 h2 h3 (by simp))
      (fun a ha => by simp only [eqDiff2, List.mem_append]; exact Or.inl (Or.inr ha))
  | eqDiff3 =>
    obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr
    exact fam (nm := .eqDiff3) (s := "z") (h := v "y") (by omega) (pr h1 h2 h3 (by simp))
      (fun a ha => by simp only [eqDiff3, List.mem_append]; exact Or.inl (Or.inr ha))
  | prpAdp =>
    obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr
    exact fam (nm := .prpAdp) (s := "p") (h := v "y") (by omega) (pr h1 h2 h3 (by simp))
      (fun a ha => by simp only [prpAdp, List.mem_append]; exact Or.inl (Or.inr ha))
  | caxAdc =>
    obtain ⟨n, i, j, h1, h2, h3, rfl⟩ := hr
    exact fam (nm := .caxAdc) (s := "c") (h := v "y") (by omega) (pr h1 h2 h3 (by simp))
      (fun a ha => by simp only [caxAdc, List.mem_append]; exact Or.inl (Or.inr ha))

/-- The four literal-ranging datatype rules, restricted to the literals of
`G`, hold in an accepted graph for every datatype map that agrees with the
table. -/
theorem dt_holds {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D) {mem : Full.Triple → Bool}
    {G : Graph} (hdt : dtCheck tab mem G.lits = true) {nm : RuleName} {r : Rule}
    (hd : nm = .dtType2 ∨ nm = .dtEq ∨ nm = .dtDiff ∨ nm = .dtNotType) (hr : nm.InstOn D G r) :
    r.Holds (herb mem) := by
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨lt, dt, v, hl, hdt', hv, hin, rfl⟩ := hr
    intro σ _ a ha
    simp only [Head.holds, List.mem_singleton] at ha
    subst ha
    apply holds_herb.2
    obtain ⟨c, hc⟩ := dtCheck_cls hdt hl
    obtain ⟨k, rfl⟩ := LitTable.cls_of_value hag hc hv
    obtain ⟨nd, hnd, hmem, -⟩ := (dtCheck_at hdt hl hc).1 dt hdt'
    apply hmem
    rcases hin with h | ⟨hn, hvs⟩
    · exact Or.inl h
    · rw [LitTable.ndt_eq hag hnd] at hn
      subst hn
      exact Or.inr ⟨rfl, (LitTable.vs_iff hag hc hnd hv).1 hvs⟩
  · obtain ⟨lt₁, lt₂, v, hl₁, hl₂, hv₁, hv₂, rfl⟩ := hr
    intro σ _ a ha
    simp only [Head.holds, List.mem_singleton] at ha
    subst ha
    apply holds_herb.2
    obtain ⟨c₁, hc₁⟩ := dtCheck_cls hdt hl₁
    obtain ⟨k₁, rfl⟩ := LitTable.cls_of_value hag hc₁ hv₁
    obtain ⟨c₂, hc₂⟩ := dtCheck_cls hdt hl₂
    obtain ⟨k₂, rfl⟩ := LitTable.cls_of_value hag hc₂ hv₂
    have hk := (LitTable.value_eq_iff hag hc₁ hc₂).1 (by rw [hv₁, hv₂])
    exact ((dtCheck_at hdt hl₁ hc₁).2 lt₂ hl₂ k₂ hc₂).1 hk
  · obtain ⟨lt₁, lt₂, v₁, v₂, hl₁, hl₂, hv₁, hv₂, hne, rfl⟩ := hr
    intro σ _ a ha
    simp only [Head.holds, List.mem_singleton] at ha
    subst ha
    apply holds_herb.2
    obtain ⟨c₁, hc₁⟩ := dtCheck_cls hdt hl₁
    obtain ⟨k₁, rfl⟩ := LitTable.cls_of_value hag hc₁ hv₁
    obtain ⟨c₂, hc₂⟩ := dtCheck_cls hdt hl₂
    obtain ⟨k₂, rfl⟩ := LitTable.cls_of_value hag hc₂ hv₂
    have hk : k₁ ≠ k₂ := fun he => hne (by
      have := (LitTable.value_eq_iff hag hc₁ hc₂).2 he
      rw [hv₁, hv₂] at this; exact Option.some.inj this)
    exact ((dtCheck_at hdt hl₁ hc₁).2 lt₂ hl₂ k₂ hc₂).2 hk
  · obtain ⟨lt, dt, v, hl, hdt', hv, ⟨hn, hvs⟩, rfl⟩ := hr
    intro σ hbody
    have hb := holds_herb.1 (hbody _ (List.mem_singleton_self _))
    obtain ⟨c, hc⟩ := dtCheck_cls hdt hl
    obtain ⟨k, rfl⟩ := LitTable.cls_of_value hag hc hv
    obtain ⟨nd, hnd, -, hout⟩ := (dtCheck_at hdt hl hc).1 dt hdt'
    rw [LitTable.ndt_eq hag hnd] at hn
    subst hn
    have hf : tab.inVS lt dt = false := by
      cases h' : tab.inVS lt dt
      · rfl
      · exact absurd ((LitTable.vs_iff hag hc hnd hv).2 h') hvs
    have h2 : mem ⟨.lit lt, typeN, .iri dt⟩ = false := hout ⟨rfl, hf⟩
    have h3 : groundA σ (tr (lit lt) rdfType (Rules.c dt)) = ⟨.lit lt, typeN, .iri dt⟩ := rfl
    rw [h3, h2] at hb
    exact absurd hb (by simp)

/-! ## The no-side checker and its soundness -/

def isBlankN : Node → Bool
  | .bnode _ => true
  | _ => false

/-- A triple without blank nodes. -/
def isGround (t : Full.Triple) : Bool := !isBlankN t.s && !isBlankN t.p && !isBlankN t.o

/-- The no-side checker: `C` contains `G1`, is closed under every rule
instance of `RLTheoryOn D (G1 ++ G2)` for every `D` agreeing with `tab`
(no `false`-headed rule fires), and misses a ground triple of `G2`. -/
def noCheck (tab : LitTable) (G1 G2 C : Graph) : Bool :=
  let I := Idx.build C
  I.check && structCheck I && dtCheck tab I.mem (G1 ++ G2).lits &&
  G1.all I.mem && G2.any fun t => isGround t && !I.mem t

/-- Every rule of `RLTheoryOn D G` holds in the Herbrand structure of an
accepted graph. -/
theorem closure_model {tab : LitTable} {D : DatatypeMap} (hag : tab.Agrees D) {C G : Graph}
    (hok : (Idx.build C).check = true) (hs : structCheck (Idx.build C) = true)
    (hdt : dtCheck tab (Idx.build C).mem G.lits = true) {nm : RuleName} {r : Rule}
    (hr : nm.InstOn D G r) : r.Holds (herb (Idx.build C).mem) := by
  by_cases hd : nm = .dtType2 ∨ nm = .dtEq ∨ nm = .dtDiff ∨ nm = .dtNotType
  · exact dt_holds hag hdt hd hr
  · simp only [not_or] at hd
    exact struct_holds (Idx.ok_of_check hok) hs D hd (RuleName.instOn_inst hr)

theorem nodeVal_herb (mem : Full.Triple → Bool) :
    ∀ n : Node, (herb mem).nodeVal (fun b => (herb mem).const (.bnode b)) n = n
  | .bnode _ => rfl
  | .iri _ => rfl
  | .lit _ => rfl

theorem nodeVal_ground (mem : Full.Triple → Bool) (β : BNode → Node) :
    ∀ n : Node, isBlankN n = false → (herb mem).nodeVal β n = n
  | .bnode _, h => by simp [isBlankN] at h
  | .iri _, _ => rfl
  | .lit _, _ => rfl

/-- **The no side.** An accepted graph is a finite Herbrand model of
`RLTheoryOn D (G1 ++ G2)` and of FO(G1) under either reading in which
FO(G2) is false, for every datatype map `D` that agrees with the table. -/
theorem noCheck_sound (D : DatatypeMap) (rd : Reading) {tab : LitTable} (hag : tab.Agrees D)
    {G1 G2 C : Graph} (h : noCheck tab G1 G2 C = true) :
    ¬ FOEntails ((RLTheoryOn D (G1 ++ G2)).add (rd.FO G1)) (FOex G2) := by
  simp only [noCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hs⟩, hdt⟩, h1⟩, t, ht, hmiss⟩ := h
  intro hent
  let M := herb (Idx.build C).mem
  let ρ : Var → M.D := fun _ => .iri (.user "")
  have hG1 : (FOsk G1).sat M ρ := by
    rw [sat_FOsk]
    intro u hu
    show (Idx.build C).mem ⟨_, _, _⟩ = true
    rw [nodeVal_herb, nodeVal_herb, nodeVal_herb]
    exact h1 u hu
  have hc := hent M ρ (by
    intro ψ hψ
    rcases hψ with rfl | ⟨nm, r, hr, rfl⟩
    · cases rd
      · exact FOsk_imp_FOex M ρ hG1
      · exact hG1
    · exact (Rule.sat_toFormula r M ρ).2 (closure_model hag hok hs hdt hr))
  obtain ⟨β, hβ⟩ := sat_FOex.1 hc
  simp only [isGround, Bool.and_eq_true, Bool.not_eq_true'] at hmiss
  obtain ⟨⟨⟨hs', hp'⟩, ho'⟩, hm'⟩ := hmiss
  have := hβ t ht
  rw [nodeVal_ground _ β _ hs', nodeVal_ground _ β _ hp', nodeVal_ground _ β _ ho'] at this
  change (Idx.build C).mem ⟨t.s, t.p, t.o⟩ = true at this
  rw [hm'] at this
  exact absurd this (by simp)

/-- **The no side for PR1**, over a generic hypothesis `H` that implies
`PR1Repaired2Hyp`: an accepted closure of `RDF(O1)` that misses a ground
triple of `RDF(O2)` certifies that O1 does not entail O2 under the Direct
Semantics, for every datatype map that agrees with the table. Completeness
(`Complete.pr1Repaired2_complete_on`) turns the Herbrand countermodel into a
Direct one. -/
theorem no_verdict {H : DatatypeMap → Ontology → Ontology → Prop}
    (hc : ∀ D O1 O2, H D O1 O2 → PR1Repaired2Hyp D O1 O2)
    (D : DatatypeMap) (O1 O2 : Ontology) (hH : H D O1 O2) {tab : LitTable} (hag : tab.Agrees D)
    {C : Graph} (h : noCheck tab (RDF O1) (RDF O2) C = true) : ¬ DEntails D O1 O2 :=
  fun hent => noCheck_sound D .existential hag h
    (Complete.pr1Repaired2_complete_on D .existential O1 O2 (hc D O1 O2 hH) hent)

end Bridge
end OwlRlPr1
