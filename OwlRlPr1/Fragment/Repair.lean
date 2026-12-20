import OwlRlPr1.Fragment.Counterexample

/-!
# The repair: without anonymous individuals the rules are sound

Two results.

1. `repaired_direct`, `repaired_direct_s`: in both counterexamples, replacing
   the anonymous individual `_:x` by a fresh named individual `:n` makes the
   Direct entailment true (and the first-order derivation still goes
   through), so the two sides agree again. The defect is the anonymous
   individual and nothing else in the example.

2. `repaired_sound`: the "if" direction of PR1 holds for every O1 in the
   fragment that has no anonymous individual and no punning, every O2 made of
   PR1 assertions, and every rule set made of prp-key (any number of key
   properties) and the six equality rules of Table 4 with an atom head
   (eq-ref, eq-sym, eq-trans, eq-rep-s, eq-rep-p, eq-rep-o). The premise graph
   may be read with Skolem constants, the strongest premise, so the result
   covers the existential reading too (`repaired_sound_ex`).

The proof of 2 builds, from a model J of O1, a first-order structure whose
domain holds the NAMED objects of J, its data values, and syntactic copies
of the class and property names and list cells of RDF(O1). `owl:sameAs` is
identity, so the equality rules hold trivially, and `rdf:type` and property
triples are true only of NAMED objects, which is exactly the guard Table 9
puts on keys. An anonymous individual would need an object outside NAMED as
the value of its blank node, and the structure has none: that is the step
that fails for the counterexample.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Repair

open Counterexample

/-! ## 1. The counterexamples with `_:x` named -/

/-- O1 with `_:x` replaced by the fresh named individual `:n`. -/
def O1n : Ontology :=
  [ .declClass .C, .declDataProperty .dp, .declObjectProperty .op,
    .declNamedIndividual .a, .declNamedIndividual .b,
    .hasKey .C [] [.dp],
    .classAssertion .C (.named .a),
    .classAssertion .C (.named .n),
    .dataPropertyAssertion .dp (.named .a) .one,
    .dataPropertyAssertion .dp (.named .n) .one,
    .objectPropertyAssertion .op (.named .n) (.named .b) ]

theorem hyp_n : PR1Hyp O1n O2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- With `:n` named, the key identifies `:n` with `:a`, so O1n entails O2. -/
theorem repaired_direct : DEntails O1n O2 := by
  intro I ⟨f, hf⟩
  refine ⟨f, ?_⟩
  intro ax hax
  simp only [O2, List.mem_singleton] at hax
  subst hax
  have hk := hf (.hasKey .C [] [.dp]) (by simp [O1n])
  have ha := hf (.classAssertion .C (.named .a)) (by simp [O1n])
  have hn := hf (.classAssertion .C (.named .n)) (by simp [O1n])
  have hda := hf (.dataPropertyAssertion .dp (.named .a) .one) (by simp [O1n])
  have hdn := hf (.dataPropertyAssertion .dp (.named .n) .one) (by simp [O1n])
  have hop := hf (.objectPropertyAssertion .op (.named .n) (.named .b)) (by simp [O1n])
  simp only [Interp.sat] at hk ha hn hda hdn hop ⊢
  have heq := hk _ _ hn ((I.reinterp f).named_ok .n) ha ((I.reinterp f).named_ok .a)
    (by simp) (by simpa using ⟨_, hdn, hda⟩)
  rw [heq] at hop
  exact hop

/-- The first-order side is unchanged by the renaming. -/
theorem repaired_fo (R : Theory) (hk : R (prpKey 1).toFormula) (he : R eqRepS.toFormula) :
    FOEntails (R.add (FOex (RDF O1n))) (FOex (RDF O2)) := by
  intro M ρ hΓ
  obtain ⟨β, hG⟩ := sat_FOex.1 (hΓ _ (Or.inl rfl))
  have hK := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr hk))
  have hE := (Rule.sat_toFormula _ M ρ).1 (hΓ _ (Or.inr he))
  have h1 := hG ⟨.iri .C, .rsv .owlHasKey, .bnode (.cell 5 0)⟩ (by decide)
  have h2 := hG ⟨.bnode (.cell 5 0), .rsv .rdfFirst, .iri .dp⟩ (by decide)
  have h3 := hG ⟨.bnode (.cell 5 0), .rsv .rdfRest, .rsv .rdfNil⟩ (by decide)
  have h4 := hG ⟨.iri .a, .rsv .rdfType, .iri .C⟩ (by decide)
  have h5 := hG ⟨.iri .n, .rsv .rdfType, .iri .C⟩ (by decide)
  have h6 := hG ⟨.iri .a, .iri .dp, .lit .one⟩ (by decide)
  have h7 := hG ⟨.iri .n, .iri .dp, .lit .one⟩ (by decide)
  have h8 := hG ⟨.iri .n, .iri .op, .iri .b⟩ (by decide)
  have hsame := prpKey_one_apply M hK _ _ _ _ _ _ h1 h2 h3 h5 h7 h4 h6
  have hab := eqRepS_apply M hE _ _ _ _ hsame h8
  refine sat_FOex.2 ⟨β, ?_⟩
  intro t ht
  simp only [RDF, O2, axiomsRDF, Axiom.toRDF, Individual.node, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact hG _ (by decide)
  · exact hab

/-- O1s with `_:x` replaced by `:n`. -/
def O1sn : Ontology :=
  [ .declClass .C, .declDataProperty .dp,
    .declNamedIndividual .a, .declNamedIndividual .b,
    .hasKey .C [] [.dp],
    .classAssertion .C (.named .a),
    .classAssertion .C (.named .b),
    .classAssertion .C (.named .n),
    .dataPropertyAssertion .dp (.named .a) .one,
    .dataPropertyAssertion .dp (.named .n) .one,
    .dataPropertyAssertion .dp (.named .n) .two,
    .dataPropertyAssertion .dp (.named .b) .two ]

theorem repaired_direct_s : DEntails O1sn O2s := by
  intro I ⟨f, hf⟩
  refine ⟨f, ?_⟩
  intro ax hax
  simp only [O2s, List.mem_singleton] at hax
  subst hax
  have hk := hf (.hasKey .C [] [.dp]) (by simp [O1sn])
  have ha := hf (.classAssertion .C (.named .a)) (by simp [O1sn])
  have hb := hf (.classAssertion .C (.named .b)) (by simp [O1sn])
  have hn := hf (.classAssertion .C (.named .n)) (by simp [O1sn])
  have ha1 := hf (.dataPropertyAssertion .dp (.named .a) .one) (by simp [O1sn])
  have hn1 := hf (.dataPropertyAssertion .dp (.named .n) .one) (by simp [O1sn])
  have hn2 := hf (.dataPropertyAssertion .dp (.named .n) .two) (by simp [O1sn])
  have hb2 := hf (.dataPropertyAssertion .dp (.named .b) .two) (by simp [O1sn])
  simp only [Interp.sat] at hk ha hb hn ha1 hn1 hn2 hb2 ⊢
  have hna := hk _ _ hn ((I.reinterp f).named_ok .n) ha ((I.reinterp f).named_ok .a)
    (by simp) (by simpa using ⟨_, hn1, ha1⟩)
  have hnb := hk _ _ hn ((I.reinterp f).named_ok .n) hb ((I.reinterp f).named_ok .b)
    (by simp) (by simpa using ⟨_, hn2, hb2⟩)
  intro x hx y hy
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact hna.symm.trans hnb
  · exact hnb.symm.trans hna
  · rfl

/-! ## 2. Soundness without anonymous individuals -/

/-- No anonymous individual occurs in O. -/
def AnonFree (O : Ontology) : Prop := O.anons = []

instance (O : Ontology) : Decidable (AnonFree O) := by
  unfold AnonFree; exact inferInstance

/-- The rules covered: prp-key for every key length, prp-fp, and the six
equality rules of Table 4 whose head is an atom (eq-diff1 to eq-diff3 have
head `false`). -/
def SafeRule (φ : Formula) : Prop :=
  φ = eqRef.toFormula ∨ φ = eqSym.toFormula ∨ φ = eqTrans.toFormula ∨
  φ = eqRepS.toFormula ∨ φ = eqRepP.toFormula ∨ φ = eqRepO.toFormula ∨
  φ = prpFp.toFormula ∨ ∃ n, φ = (prpKey n).toFormula

/-- The domain of the structure built from a model. -/
inductive Dom (Obj Dat : Type) where
  | obj (o : Obj)
  | dat (v : Dat)
  | sym (i : IRI)
  | rsv (r : Reserved)
  | cell (k j : Nat)
  | other

section Build

variable (J : Interp) (O : Ontology)

abbrev D := Dom J.Obj J.Dat

/-- The value of `T(SEQ ys)` for the list of axiom `k` from position `j`. -/
def seqDom (k j : Nat) : List IRI → D J
  | [] => .rsv .rdfNil
  | _ :: _ => .cell k j

/-- Constants: an IRI used as an individual in O denotes its object; any
other IRI denotes itself. -/
def cst : Node → D J
  | .iri i => if (i, Kind.individual) ∈ O.uses then .obj (J.ind (.named i)) else .sym i
  | .rsv r => .rsv r
  | .lit l => .dat (J.lit l)
  | .bnode (.cell k j) => .cell k j
  | .bnode _ => .other

def typeT (s o : D J) : Prop :=
  match o with
  | .rsv .owlFunctionalProperty => ∃ P, s = .sym P ∧ Axiom.functionalObjectProperty P ∈ O
  | .rsv _ => True
  | .sym C => match s with
    | .obj x => J.named x ∧ J.cls C x
    | _ => False
  | _ => False

def hasKeyT (s u : D J) : Prop :=
  ∃ k C ops dps, O[k]? = some (.hasKey C ops dps) ∧ s = .sym C ∧ u = seqDom J k 0 (ops ++ dps)

def firstT (s e : D J) : Prop :=
  ∃ k j C ops dps P, O[k]? = some (.hasKey C ops dps) ∧ s = .cell k j ∧
    (ops ++ dps)[j]? = some P ∧ e = .sym P

def restT (s u : D J) : Prop :=
  ∃ k j C ops dps, O[k]? = some (.hasKey C ops dps) ∧ s = .cell k j ∧
    j < (ops ++ dps).length ∧ u = seqDom J k (j + 1) ((ops ++ dps).drop (j + 1))

def propT (P : IRI) : D J → D J → Prop
  | .obj x, .obj y => J.named x ∧ J.named y ∧ (P, Kind.dataProperty) ∉ O.uses ∧ J.op P x y
  | .obj x, .dat w => J.named x ∧ (P, Kind.objectProperty) ∉ O.uses ∧ J.dp P x w
  | _, _ => False

def T (s p o : D J) : Prop :=
  match p with
  | .rsv .owlSameAs => s = o
  | .rsv .rdfType => typeT J O s o
  | .rsv .owlHasKey => hasKeyT J O s o
  | .rsv .rdfFirst => firstT J O s o
  | .rsv .rdfRest => restT J O s o
  | .rsv .rdfsSubPropertyOf => True
  | .rsv .rdfsDomain => True
  | .rsv .rdfsRange => True
  | .sym P => propT J O P s o
  | _ => False

/-- The structure. -/
def model : Structure where
  D := D J
  T := T J O
  const := cst J O

theorem model_sameAs (s o : D J) :
    (model J O).T s ((model J O).const (.rsv .owlSameAs)) o ↔ s = o := Iff.rfl

theorem eval_rsv (σ : Var → D J) (r : Reserved) :
    (rsv r).eval (model J O) σ = .rsv r := rfl

/-! ### The equality rules hold, because `owl:sameAs` is identity -/

theorem eqRef_holds : eqRef.Holds (model J O) := by
  intro σ _ a ha
  simp only [eqRef, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact rfl

theorem eqSym_holds : eqSym.Holds (model J O) := by
  intro σ hb a ha
  simp only [eqSym, List.mem_singleton] at ha hb
  subst ha
  exact (hb _ rfl).symm

theorem eqTrans_holds : eqTrans.Holds (model J O) := by
  intro σ hb a ha
  simp only [eqTrans, List.mem_singleton] at ha
  subst ha
  have h1 := hb _ (List.mem_cons_self ..)
  have h2 := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact Eq.trans h1 h2

theorem eqRepS_holds : eqRepS.Holds (model J O) := by
  intro σ hb a ha
  simp only [eqRepS, List.mem_singleton] at ha
  subst ha
  have h1 : σ .s = σ .s' := hb _ (List.mem_cons_self ..)
  have h2 := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp only [Atom.holds, Term.eval] at h2 ⊢
  rw [← h1]; exact h2

theorem eqRepP_holds : eqRepP.Holds (model J O) := by
  intro σ hb a ha
  simp only [eqRepP, List.mem_singleton] at ha
  subst ha
  have h1 : σ .p = σ .p' := hb _ (List.mem_cons_self ..)
  have h2 := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp only [Atom.holds, Term.eval] at h2 ⊢
  rw [← h1]; exact h2

theorem eqRepO_holds : eqRepO.Holds (model J O) := by
  intro σ hb a ha
  simp only [eqRepO, List.mem_singleton] at ha
  subst ha
  have h1 : σ .o = σ .o' := hb _ (List.mem_cons_self ..)
  have h2 := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp only [Atom.holds, Term.eval] at h2 ⊢
  rw [← h1]; exact h2

/-! ### prp-key holds, because keys hold in J on NAMED -/

theorem seqDom_ne_cell {k j k' j' : Nat} {l : List IRI} (h : seqDom J k j l = .cell k' j') :
    l ≠ [] := by
  intro hl; subst hl; simp [seqDom] at h

theorem seqDom_eq_nil {k j : Nat} {l : List IRI} (h : seqDom J k j l = .rsv .rdfNil) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp [seqDom] at h

theorem seqDom_cons {k j : Nat} {l : List IRI} (h : l ≠ []) : seqDom J k j l = .cell k j := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem hasKey_unique {k : Nat} {C C' : IRI} {ops ops' dps dps' : List IRI}
    (h : O[k]? = some (.hasKey C ops dps)) (h' : O[k]? = some (.hasKey C' ops' dps')) :
    C = C' ∧ ops = ops' ∧ dps = dps' := by
  rw [h] at h'
  simp only [Option.some.injEq, Axiom.hasKey.injEq] at h'
  exact h'

/-- What `LIST[h, ?p(i+1), ..., ?p(i+n)]` forces in the structure when `h`
is the cell at position `j` of the key list of axiom `k`: the list from `j`
has exactly `n` elements, and `?p(i+m+1)` denotes the element at `j + m`. -/
theorem list_forces {σ : Var → D J} {k : Nat} {C : IRI} {ops dps : List IRI}
    (hk : O[k]? = some (.hasKey C ops dps)) :
    ∀ (n i j : Nat) (h : Term), 0 < n → h.eval (model J O) σ = .cell k j →
      (∀ a ∈ listAtoms h i n, a.holds (model J O) σ) →
      (ops ++ dps).length = j + n ∧
      ∀ m < n, ∃ P, (ops ++ dps)[j + m]? = some P ∧ σ (.key (i + m)) = .sym P
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, i, j, h, _, hh, hl => by
    have hf : firstT J O (.cell k j) (σ (.key i)) := by
      have h' : firstT J O (h.eval (model J O) σ) (σ (.key i)) :=
        hl ⟨h, rsv .rdfFirst, .var (.key i)⟩ (by simp [listAtoms])
      rwa [hh] at h'
    have hr : restT J O (.cell k j) (.rsv .rdfNil) := by
      have h' : restT J O (h.eval (model J O) σ) (.rsv .rdfNil) :=
        hl ⟨h, rsv .rdfRest, rsv .rdfNil⟩ (by simp [listAtoms])
      rwa [hh] at h'
    obtain ⟨k1, j1, C1, ops1, dps1, P, hk1, hc1, hP, hσ⟩ := hf
    simp only [Dom.cell.injEq] at hc1
    obtain ⟨rfl, rfl⟩ := hc1
    obtain ⟨-, rfl, rfl⟩ := hasKey_unique O hk hk1
    obtain ⟨k2, j2, C2, ops2, dps2, hk2, hc2, hlt, hnil⟩ := hr
    simp only [Dom.cell.injEq] at hc2
    obtain ⟨rfl, rfl⟩ := hc2
    obtain ⟨-, rfl, rfl⟩ := hasKey_unique O hk hk2
    have hdrop := seqDom_eq_nil J hnil.symm
    have hlen : (ops ++ dps).length ≤ j + 1 := List.drop_eq_nil_iff.1 hdrop
    refine ⟨by omega, ?_⟩
    intro m hm
    have : m = 0 := by omega
    subst this
    exact ⟨P, hP, hσ⟩
  | n + 2, i, j, h, _, hh, hl => by
    have hf : firstT J O (.cell k j) (σ (.key i)) := by
      have h' : firstT J O (h.eval (model J O) σ) (σ (.key i)) :=
        hl ⟨h, rsv .rdfFirst, .var (.key i)⟩ (by simp [listAtoms])
      rwa [hh] at h'
    have hr : restT J O (.cell k j) (σ (.cell i)) := by
      have h' : restT J O (h.eval (model J O) σ) (σ (.cell i)) :=
        hl ⟨h, rsv .rdfRest, .var (.cell i)⟩ (by simp [listAtoms])
      rwa [hh] at h'
    have htail : ∀ a ∈ listAtoms (.var (.cell i)) (i + 1) (n + 1), a.holds (model J O) σ :=
      fun a ha => hl a (by simp [listAtoms, ha])
    obtain ⟨k1, j1, C1, ops1, dps1, P, hk1, hc1, hP, hσ⟩ := hf
    simp only [Dom.cell.injEq] at hc1
    obtain ⟨rfl, rfl⟩ := hc1
    obtain ⟨-, rfl, rfl⟩ := hasKey_unique O hk hk1
    obtain ⟨k2, j2, C2, ops2, dps2, hk2, hc2, hlt, hnext⟩ := hr
    simp only [Dom.cell.injEq] at hc2
    obtain ⟨rfl, rfl⟩ := hc2
    obtain ⟨-, rfl, rfl⟩ := hasKey_unique O hk hk2
    -- the next cell is a cell, not rdf:nil, because the tail list has a first element
    have hne : (ops ++ dps).drop (j + 1) ≠ [] := by
      intro hnil
      rw [hnil] at hnext
      have hf2 : firstT J O (σ (.cell i)) (σ (.key (i + 1))) :=
        htail ⟨.var (.cell i), rsv .rdfFirst, .var (.key (i + 1))⟩ (by
          cases n <;> simp [listAtoms])
      rw [hnext] at hf2
      obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hf2
      cases hc
    rw [seqDom_cons J hne] at hnext
    obtain ⟨hlen, hm⟩ := list_forces hk (n + 1) (i + 1) (j + 1) (.var (.cell i))
      (Nat.succ_pos n) hnext htail
    refine ⟨by omega, ?_⟩
    intro m hm'
    cases m with
    | zero => exact ⟨P, by simpa using hP, by simpa using hσ⟩
    | succ m =>
      obtain ⟨Q, hQ, hσQ⟩ := hm m (by omega)
      refine ⟨Q, ?_, ?_⟩
      · have : j + (m + 1) = j + 1 + m := by omega
        rw [this]; exact hQ
      · have : i + (m + 1) = i + 1 + m := by omega
        rw [this]; exact hσQ

variable {J O}

theorem uses_of_mem {ax : Axiom} {u : IRI × Kind} (hax : ax ∈ O) (hu : u ∈ ax.uses) :
    u ∈ O.uses :=
  List.mem_flatMap.2 ⟨ax, hax, hu⟩

theorem typeT_sym {s : D J} {C : IRI} (h : typeT J O s (.sym C)) :
    ∃ x, s = .obj x ∧ J.named x ∧ J.cls C x := by
  cases s with
  | obj o => exact ⟨o, rfl, h⟩
  | _ => exact absurd h id

theorem propT_obj {P : IRI} {x : J.Obj} {v : D J} (h : propT J O P (.obj x) v) :
    (∃ z, v = .obj z ∧ J.named z ∧ (P, Kind.dataProperty) ∉ O.uses ∧ J.op P x z) ∨
    (∃ w, v = .dat w ∧ (P, Kind.objectProperty) ∉ O.uses ∧ J.dp P x w) := by
  cases v with
  | obj z => exact Or.inl ⟨z, rfl, h.2⟩
  | dat w => exact Or.inr ⟨w, rfl, h.2⟩
  | _ => exact absurd h id

theorem prpKey_holds (hJ : ∀ ax ∈ O, J.sat ax) (n : Nat) : (prpKey n).Holds (model J O) := by
  intro σ hb a ha
  simp only [prpKey, List.mem_singleton] at ha
  subst ha
  show σ .x = σ .y
  have mem : ∀ a, a ∈ (prpKey n).body → a.holds (model J O) σ := hb
  simp only [prpKey] at mem
  have hA : hasKeyT J O (σ .c) ((keyListHead n).eval (model J O) σ) :=
    mem ⟨.var .c, rsv .owlHasKey, keyListHead n⟩ (by simp)
  have hX : typeT J O (σ .x) (σ .c) := mem ⟨.var .x, rsv .rdfType, .var .c⟩ (by simp)
  have hY : typeT J O (σ .y) (σ .c) := mem ⟨.var .y, rsv .rdfType, .var .c⟩ (by simp)
  have hXs : ∀ i < n, (model J O).T (σ .x) (σ (.key i)) (σ (.val i)) := fun i hi =>
    mem ⟨.var .x, .var (.key i), .var (.val i)⟩ (by simp [hi])
  have hYs : ∀ i < n, (model J O).T (σ .y) (σ (.key i)) (σ (.val i)) := fun i hi =>
    mem ⟨.var .y, .var (.key i), .var (.val i)⟩ (by simp [hi])
  have hL : ∀ a ∈ listAtoms (.var .u) 0 n, a.holds (model J O) σ := fun a ha =>
    mem a (by simp [ha])
  obtain ⟨k, C, ops, dps, hk, hc, hu⟩ := hA
  have hkO : Axiom.hasKey C ops dps ∈ O := List.mem_of_getElem? hk
  rw [hc] at hX hY
  -- x and y are NAMED members of C
  obtain ⟨x', hx', hxn, hxc⟩ := typeT_sym hX
  obtain ⟨y', hy', hyn, hyc⟩ := typeT_sym hY
  -- the key list is the list of ?p's
  have hlist : (ops ++ dps).length = n ∧
      ∀ m < n, ∃ P, (ops ++ dps)[m]? = some P ∧ σ (.key m) = .sym P := by
    cases n with
    | zero =>
      have : seqDom J k 0 (ops ++ dps) = .rsv .rdfNil := by
        rw [← hu]; rfl
      exact ⟨by simp [seqDom_eq_nil J this], fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ n =>
      have hne : ops ++ dps ≠ [] := by
        intro hnil
        have hf := hL ⟨.var .u, rsv .rdfFirst, .var (.key 0)⟩ (by
          cases n <;> simp [listAtoms])
        simp only [keyListHead, Term.eval] at hu
        simp only [Atom.holds, Term.eval, model, T, hu, hnil, seqDom] at hf
        obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hf
        cases hc
      simp only [keyListHead, Term.eval] at hu
      rw [seqDom_cons J hne] at hu
      obtain ⟨hlen, hm⟩ := list_forces J O hk (n + 1) 0 0 (.var .u) (Nat.succ_pos n) hu hL
      refine ⟨by omega, fun m hm' => ?_⟩
      obtain ⟨P, hP, hσ⟩ := hm m hm'
      rw [Nat.zero_add] at hP hσ
      exact ⟨P, hP, hσ⟩
  obtain ⟨hlen, hkeys⟩ := hlist
  have hkey := hJ _ hkO
  simp only [Interp.sat] at hkey
  have heq : x' = y' := by
    apply hkey x' y' hxc hxn hyc hyn
    · intro p hp
      have hpL : p ∈ ops ++ dps := List.mem_append_left _ hp
      obtain ⟨m, hm, hpm⟩ := List.getElem_of_mem hpL
      obtain ⟨P, hP, hσ⟩ := hkeys m (by omega)
      have : P = p := by rw [List.getElem?_eq_getElem hm, hpm] at hP; exact (Option.some.inj hP).symm
      subst this
      have hobj : (P, Kind.objectProperty) ∈ O.uses :=
        uses_of_mem hkO (by simp [Axiom.uses, hp])
      have hx : propT J O P (.obj x') (σ (.val m)) := by
        have := hXs m (by omega); rw [hx', hσ] at this; exact this
      have hy : propT J O P (.obj y') (σ (.val m)) := by
        have := hYs m (by omega); rw [hy', hσ] at this; exact this
      rcases propT_obj hx with ⟨z, hz, hzn, -, hxz⟩ | ⟨w, -, hno, -⟩
      · rcases propT_obj hy with ⟨z', hz', -, -, hyz⟩ | ⟨w, hw, -, -⟩
        · rw [hz] at hz'; cases hz'
          exact ⟨z, hxz, hyz, hzn⟩
        · rw [hz] at hw; cases hw
      · exact absurd hobj hno
    · intro p hp
      have hpL : p ∈ ops ++ dps := List.mem_append_right _ hp
      obtain ⟨m, hm, hpm⟩ := List.getElem_of_mem hpL
      obtain ⟨P, hP, hσ⟩ := hkeys m (by omega)
      have : P = p := by rw [List.getElem?_eq_getElem hm, hpm] at hP; exact (Option.some.inj hP).symm
      subst this
      have hdat : (P, Kind.dataProperty) ∈ O.uses :=
        uses_of_mem hkO (by simp [Axiom.uses, hp])
      have hx : propT J O P (.obj x') (σ (.val m)) := by
        have := hXs m (by omega); rw [hx', hσ] at this; exact this
      have hy : propT J O P (.obj y') (σ (.val m)) := by
        have := hYs m (by omega); rw [hy', hσ] at this; exact this
      rcases propT_obj hx with ⟨z, -, -, hno, -⟩ | ⟨w, hw, -, hxw⟩
      · exact absurd hdat hno
      · rcases propT_obj hy with ⟨z, hz, -, -, -⟩ | ⟨w', hw', -, hyw⟩
        · rw [hw] at hz; cases hz
        · rw [hw] at hw'; cases hw'
          exact ⟨w, hxw, hyw⟩
  rw [hx', hy', heq]

theorem prpFp_holds (hJ : ∀ ax ∈ O, J.sat ax) : prpFp.Holds (model J O) := by
  intro σ hb a ha
  simp only [prpFp, List.mem_singleton] at ha
  subst ha
  show σ .y = σ .z
  have h1 : typeT J O (σ .p) (.rsv .owlFunctionalProperty) := hb _ (List.mem_cons_self ..)
  have h2 : (model J O).T (σ .x) (σ .p) (σ .y) :=
    hb ⟨.var .x, .var .p, .var .y⟩ (by simp [prpFp])
  have h3 : (model J O).T (σ .x) (σ .p) (σ .z) :=
    hb ⟨.var .x, .var .p, .var .z⟩ (by simp [prpFp])
  obtain ⟨P, hP, hfun⟩ := h1
  have hobj : (P, Kind.objectProperty) ∈ O.uses := uses_of_mem hfun (by simp [Axiom.uses])
  rw [hP] at h2 h3
  change propT J O P (σ .x) (σ .y) at h2
  change propT J O P (σ .x) (σ .z) at h3
  have hsat := hJ _ hfun
  simp only [Interp.sat] at hsat
  cases hx : σ .x with
  | obj x =>
    rw [hx] at h2 h3
    rcases propT_obj h2 with ⟨z1, hz1, -, -, h21⟩ | ⟨w, -, hno, -⟩
    · rcases propT_obj h3 with ⟨z2, hz2, -, -, h31⟩ | ⟨w, -, hno, -⟩
      · rw [hz1, hz2, hsat x z1 z2 h21 h31]
      · exact absurd hobj hno
    · exact absurd hobj hno
  | _ => rw [hx] at h2; exact absurd h2 id

/-! ### FO(RDF(O)) holds -/

theorem cst_iri_ind {i : IRI} (h : (i, Kind.individual) ∈ O.uses) :
    cst J O (.iri i) = .obj (J.ind (.named i)) := by
  simp [cst, h]

theorem cst_iri_sym {i : IRI} (h : (i, Kind.individual) ∉ O.uses) :
    cst J O (.iri i) = .sym i := by
  simp [cst, h]

theorem not_ind_of_pun (hpun : PunningFree O) {i : IRI} {k : Kind} (hk : k ≠ .individual)
    (h : (i, k) ∈ O.uses) : (i, Kind.individual) ∉ O.uses :=
  fun hi => hk (hpun.unique h hi)

theorem mem_axiomsRDF {t : Triple} :
    ∀ {O : Ontology} {m : Nat}, t ∈ axiomsRDF m O →
      ∃ (k : Nat) (ax : Axiom), O[k]? = some ax ∧ t ∈ ax.toRDF (m + k)
  | [], _, h => by simp [axiomsRDF] at h
  | ax :: O, m, h => by
    simp only [axiomsRDF, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, ax, rfl, by simpa using h⟩
    · obtain ⟨k, ax', hk, ht⟩ := mem_axiomsRDF h
      refine ⟨k + 1, ax', by simpa using hk, ?_⟩
      have : m + (k + 1) = m + 1 + k := by omega
      rw [this]; exact ht

theorem mem_axiomsRDF_of {t : Triple} :
    ∀ {O : Ontology} {m k : Nat} {ax : Axiom}, O[k]? = some ax → t ∈ ax.toRDF (m + k) →
      t ∈ axiomsRDF m O
  | [], _, _, _, h, _ => by simp at h
  | ax' :: O, m, 0, ax, h, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [axiomsRDF, List.mem_append]
    exact Or.inl (by simpa using ht)
  | ax' :: O, m, k + 1, ax, h, ht => by
    simp only [List.getElem?_cons_succ] at h
    simp only [axiomsRDF, List.mem_append]
    have : m + (k + 1) = m + 1 + k := by omega
    rw [this] at ht
    exact Or.inr (mem_axiomsRDF_of h ht)

theorem mem_seqTriples {k : Nat} {t : Triple} :
    ∀ {j : Nat} {l : List IRI}, t ∈ seqTriples k j l →
      (∃ m y, l[m]? = some y ∧ t = ⟨.bnode (.cell k (j + m)), .rsv .rdfFirst, .iri y⟩) ∨
      (∃ m, m < l.length ∧
        t = ⟨.bnode (.cell k (j + m)), .rsv .rdfRest, seqNode k (j + m + 1) (l.drop (m + 1))⟩)
  | _, [], h => by simp [seqTriples] at h
  | j, y :: ys, h => by
    simp only [seqTriples, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨0, y, rfl, rfl⟩
    · exact Or.inr ⟨0, by simp, rfl⟩
    · rcases mem_seqTriples h with ⟨m, z, hz, rfl⟩ | ⟨m, hm, rfl⟩
      · refine Or.inl ⟨m + 1, z, by simpa using hz, ?_⟩
        have : j + 1 + m = j + (m + 1) := by omega
        rw [this]
      · refine Or.inr ⟨m + 1, by simp; omega, ?_⟩
        have : j + 1 + m = j + (m + 1) := by omega
        rw [this]; rfl

theorem mem_sameChain {t : Triple} :
    ∀ {xs : List Individual}, t ∈ sameChain xs →
      ∃ a b, a ∈ xs ∧ b ∈ xs ∧ t = ⟨a.node, .rsv .owlSameAs, b.node⟩
  | [], h => by simp [sameChain] at h
  | [_], h => by simp [sameChain] at h
  | x :: y :: rest, h => by
    simp only [sameChain, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, y, by simp, by simp, rfl⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_sameChain h
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, rfl⟩

theorem cst_seqNode (k j : Nat) (l : List IRI) : cst J O (seqNode k j l) = seqDom J k j l := by
  cases l <;> rfl

/-- The anonymous-free hypothesis, per axiom. -/
theorem anons_nil_of_mem (hanon : AnonFree O) {ax : Axiom} (hax : ax ∈ O) : ax.anons = [] := by
  unfold AnonFree Ontology.anons at hanon
  exact List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    (List.eq_nil_iff_forall_not_mem.1 hanon) x (List.mem_flatMap.2 ⟨ax, hax, hx⟩)

theorem named_of_anons {x : Individual} (h : x.anons = []) : ∃ i, x = .named i := by
  cases x with
  | named i => exact ⟨i, rfl⟩
  | anon _ => simp [Individual.anons] at h

/-- Every triple of RDF(O) holds in the structure. -/
theorem graph_holds (hJ : ∀ ax ∈ O, J.sat ax) (hpun : PunningFree O) (hanon : AnonFree O) :
    ∀ t ∈ RDF O, T J O (cst J O t.s) (cst J O t.p) (cst J O t.o) := by
  intro t ht
  simp only [RDF, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact trivial
  obtain ⟨k, ax, hk, ht⟩ := mem_axiomsRDF ht
  simp only [Nat.zero_add] at ht
  have hax : ax ∈ O := List.mem_of_getElem? hk
  have hsat := hJ ax hax
  have hanx := anons_nil_of_mem hanon hax
  have hind : ∀ i, (i, Kind.individual) ∈ ax.uses → cst J O (.iri i) = .obj (J.ind (.named i)) :=
    fun i hi => cst_iri_ind (uses_of_mem hax hi)
  have hsym : ∀ i k, k ≠ Kind.individual → (i, k) ∈ ax.uses → cst J O (.iri i) = .sym i :=
    fun i k hk hi => cst_iri_sym (not_ind_of_pun hpun hk (uses_of_mem hax hi))
  cases ax with
  | declClass _ | declObjectProperty _ | declDataProperty _ | declAnnotationProperty _
  | declNamedIndividual _ =>
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht; exact trivial
  | subAnnotationPropertyOf _ _ | annotationPropertyDomain _ _ | annotationPropertyRange _ _ =>
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht; exact trivial
  | hasKey C ops dps =>
    simp only [Axiom.toRDF, List.mem_cons] at ht
    rcases ht with rfl | ht
    · show hasKeyT J O _ _
      rw [hsym C .cls (by decide) (by simp [Axiom.uses]), cst_seqNode]
      exact ⟨k, C, ops, dps, hk, rfl, rfl⟩
    · rcases mem_seqTriples ht with ⟨m, y, hy, rfl⟩ | ⟨m, hm, rfl⟩
      · show firstT J O _ _
        have hyu : (y, Kind.objectProperty) ∈ Axiom.uses (.hasKey C ops dps) ∨
            (y, Kind.dataProperty) ∈ Axiom.uses (.hasKey C ops dps) := by
          have := List.mem_of_getElem? hy
          simp only [List.mem_append] at this
          rcases this with h | h
          · exact Or.inl (by simp [Axiom.uses, h])
          · exact Or.inr (by simp [Axiom.uses, h])
        have hc : cst J O (.iri y) = .sym y := by
          rcases hyu with h | h
          · exact hsym y _ (by decide) h
          · exact hsym y _ (by decide) h
        rw [hc]
        exact ⟨k, m, C, ops, dps, y, hk, by simp [cst], hy, rfl⟩
      · show restT J O _ _
        refine ⟨k, m, C, ops, dps, hk, by simp [cst], hm, ?_⟩
        rw [cst_seqNode, Nat.zero_add]
  | functionalObjectProperty P =>
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht
    change typeT J O (cst J O (.iri P)) (.rsv .owlFunctionalProperty)
    rw [hsym P .objectProperty (by decide) (by simp [Axiom.uses])]
    exact ⟨P, rfl, hax⟩
  | classAssertion C x =>
    obtain ⟨a, rfl⟩ := named_of_anons (by simpa [Axiom.anons] using hanx)
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht
    show typeT J O _ _
    simp only [Individual.node]
    rw [hind a (by simp [Axiom.uses, Individual.uses]),
        hsym C .cls (by decide) (by simp [Axiom.uses])]
    exact ⟨J.named_ok a, hsat⟩
  | objectPropertyAssertion P x y =>
    have hx : x.anons = [] ∧ y.anons = [] := by
      simpa [Axiom.anons] using hanx
    obtain ⟨a, rfl⟩ := named_of_anons hx.1
    obtain ⟨b, rfl⟩ := named_of_anons hx.2
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht
    simp only [Individual.node]
    rw [hind a (by simp [Axiom.uses, Individual.uses]),
        hind b (by simp [Axiom.uses, Individual.uses]),
        hsym P .objectProperty (by decide) (by simp [Axiom.uses])]
    change propT J O P (.obj (J.ind (.named a))) (.obj (J.ind (.named b)))
    refine ⟨J.named_ok a, J.named_ok b, fun h => ?_, hsat⟩
    have := hpun.unique (uses_of_mem (u := (P, Kind.objectProperty)) hax (by simp [Axiom.uses])) h
    cases this
  | dataPropertyAssertion P x v =>
    obtain ⟨a, rfl⟩ := named_of_anons (by simpa [Axiom.anons] using hanx)
    simp only [Axiom.toRDF, List.mem_singleton] at ht
    subst ht
    simp only [Individual.node]
    rw [hind a (by simp [Axiom.uses, Individual.uses]),
        hsym P .dataProperty (by decide) (by simp [Axiom.uses])]
    change propT J O P (.obj (J.ind (.named a))) (.dat (J.lit v))
    refine ⟨J.named_ok a, fun h => ?_, hsat⟩
    have := hpun.unique (uses_of_mem (u := (P, Kind.dataProperty)) hax (by simp [Axiom.uses])) h
    cases this
  | sameIndividual xs =>
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_sameChain ht
    have hnamed : ∀ z ∈ xs, ∃ i, z = .named i := fun z hz =>
      named_of_anons (List.eq_nil_iff_forall_not_mem.2 fun w hw =>
        (List.eq_nil_iff_forall_not_mem.1 hanx) w
          (by simp only [Axiom.anons]; exact List.mem_flatMap.2 ⟨z, hz, hw⟩))
    obtain ⟨i, rfl⟩ := hnamed a ha
    obtain ⟨i', rfl⟩ := hnamed b hb
    show cst J O _ = cst J O _
    simp only [Individual.node]
    rw [hind i (List.mem_flatMap.2 ⟨_, ha, by simp [Individual.uses]⟩),
        hind i' (List.mem_flatMap.2 ⟨_, hb, by simp [Individual.uses]⟩)]
    exact congrArg Dom.obj (hsat _ ha _ hb)

/-! ### Reading O2 back -/

theorem cst_iri_eq {a b : IRI} (h : cst J O (.iri a) = cst J O (.iri b)) :
    J.ind (.named a) = J.ind (.named b) := by
  by_cases ha : (a, Kind.individual) ∈ O.uses <;> by_cases hb : (b, Kind.individual) ∈ O.uses <;>
    simp [cst, ha, hb] at h
  · exact h
  · subst h; rfl

theorem chain_eq {α : Type} (g : Individual → α) :
    ∀ xs : List Individual,
      (∀ x y, (⟨x.node, .rsv .owlSameAs, y.node⟩ : Triple) ∈ sameChain xs → g x = g y) →
      ∀ a ∈ xs, ∀ b ∈ xs, g a = g b
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: rest, h => by
    have hxy : g x = g y := h x y (List.mem_cons_self ..)
    have ih := chain_eq g (y :: rest) (fun u v huv => h u v (List.mem_cons_of_mem _ huv))
    have hall : ∀ a ∈ x :: y :: rest, g a = g y := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hxy
      · exact ih a ha y (List.mem_cons_self ..)
    intro a ha b hb
    exact (hall a ha).trans (hall b hb).symm

theorem rule_holds (hJ : ∀ ax ∈ O, J.sat ax) (φ : Formula) (hφ : SafeRule φ)
    (ρ : Var → D J) : φ.sat (model J O) ρ := by
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, rfl⟩
  · exact (Rule.sat_toFormula _ _ _).2 (eqRef_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (eqSym_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (eqTrans_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (eqRepS_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (eqRepP_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (eqRepO_holds J O)
  · exact (Rule.sat_toFormula _ _ _).2 (prpFp_holds hJ)
  · exact (Rule.sat_toFormula _ _ _).2 (prpKey_holds hJ n)

end Build

/-- The repaired direction of PR1, on the fragment: if O1 has no anonymous
individual and no punning, O2 consists of PR1 assertions, and the rule set
consists of prp-key instances, prp-fp and the equality rules eq-ref, eq-sym,
eq-trans, eq-rep-s, eq-rep-p, eq-rep-o, then FO(RDF(O1)) ∪ R ⊨ FO(RDF(O2))
implies that O1 entails O2 under the Direct Semantics. The premise graph is
read with Skolem constants, which gives the most first-order entailments. -/
theorem repaired_sound (O1 O2 : Ontology) (R : Theory) (hR : ∀ φ, R φ → SafeRule φ)
    (hpun : PunningFree O1) (hanon : AnonFree O1) (h2 : OnlyPR1Assertions O2)
    (hent : FOEntails (R.add (FOsk (RDF O1))) (FOex (RDF O2))) : DEntails O1 O2 := by
  intro I ⟨f, hf⟩
  let J := I.reinterp f
  have hsat := hent (model J O1) (fun _ => .other) (by
    intro ψ hψ
    rcases hψ with rfl | hψ
    · refine sat_FOsk.2 ?_
      intro t ht
      have hv : ∀ n : Node,
          (model J O1).nodeVal (fun b => (model J O1).const (.bnode b)) n = cst J O1 n := by
        intro n; cases n <;> rfl
      rw [hv, hv, hv]
      exact graph_holds hf hpun hanon t ht
    · exact rule_holds hf ψ (hR ψ hψ) _)
  obtain ⟨β, hβ⟩ := sat_FOex.1 hsat
  refine ⟨f, ?_⟩
  intro ax hax
  have hA := h2 ax hax
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hax
  have hT : ∀ t ∈ ax.toRDF k, (model J O1).T ((model J O1).nodeVal β t.s)
      ((model J O1).nodeVal β t.p) ((model J O1).nodeVal β t.o) := fun t ht =>
    hβ t (List.mem_cons_of_mem _ (mem_axiomsRDF_of (m := 0) hk (by simpa using ht)))
  cases ax with
  | classAssertion C x =>
    cases x with
    | anon _ => simp [Axiom.isPR1Assertion] at hA
    | named a =>
      have h := hT _ (List.mem_singleton_self _)
      change T J O1 (cst J O1 (.iri a)) (.rsv .rdfType) (cst J O1 (.iri C)) at h
      show J.cls C (J.ind (.named a))
      by_cases ha : (a, Kind.individual) ∈ O1.uses <;>
        by_cases hc : (C, Kind.individual) ∈ O1.uses <;>
        simp [cst, ha, hc, T, typeT] at h
      exact h.2
  | objectPropertyAssertion P x y =>
    cases x with
    | anon _ => simp [Axiom.isPR1Assertion] at hA
    | named a =>
    cases y with
    | anon _ => simp [Axiom.isPR1Assertion] at hA
    | named b =>
      have h := hT _ (List.mem_singleton_self _)
      change T J O1 (cst J O1 (.iri a)) (cst J O1 (.iri P)) (cst J O1 (.iri b)) at h
      show J.op P (J.ind (.named a)) (J.ind (.named b))
      by_cases ha : (a, Kind.individual) ∈ O1.uses <;>
        by_cases hb : (b, Kind.individual) ∈ O1.uses <;>
        by_cases hp : (P, Kind.individual) ∈ O1.uses <;>
        simp [cst, ha, hb, hp, T, propT] at h
      exact h.2.2.2
  | dataPropertyAssertion P x v =>
    cases x with
    | anon _ => simp [Axiom.isPR1Assertion] at hA
    | named a =>
      have h := hT _ (List.mem_singleton_self _)
      change T J O1 (cst J O1 (.iri a)) (cst J O1 (.iri P)) (.dat (J.lit v)) at h
      show J.dp P (J.ind (.named a)) (J.lit v)
      by_cases ha : (a, Kind.individual) ∈ O1.uses <;>
        by_cases hp : (P, Kind.individual) ∈ O1.uses <;>
        simp [cst, ha, hp, T, propT] at h
      exact h.2.2
  | sameIndividual xs =>
    have hnamed : ∀ z ∈ xs, ∃ i, z = .named i := by
      intro z hz
      simp only [Axiom.isPR1Assertion, List.all_eq_true] at hA
      have := hA z hz
      cases z with
      | named i => exact ⟨i, rfl⟩
      | anon _ => simp at this
    have hg := chain_eq (fun z => (model J O1).nodeVal β z.node) xs (fun u v huv => hT _ huv)
    show ∀ a ∈ xs, ∀ b ∈ xs, J.ind a = J.ind b
    intro a ha b hb
    obtain ⟨i, rfl⟩ := hnamed a ha
    obtain ⟨i', rfl⟩ := hnamed b hb
    exact cst_iri_eq (hg _ ha _ hb)
  | _ => simp [Axiom.isPR1Assertion] at hA

/-- The same with the existential reading of the premise graph. -/
theorem repaired_sound_ex (O1 O2 : Ontology) (R : Theory) (hR : ∀ φ, R φ → SafeRule φ)
    (hpun : PunningFree O1) (hanon : AnonFree O1) (h2 : OnlyPR1Assertions O2)
    (hent : FOEntails (R.add (FOex (RDF O1))) (FOex (RDF O2))) : DEntails O1 O2 :=
  repaired_sound O1 O2 R hR hpun hanon h2 (hent.strengthen FOsk_imp_FOex)

/-- The general theorem reproduces `repaired_direct`: the renamed ontology
meets its hypotheses, and the first-order derivation of `repaired_fo` is
turned into the Direct entailment. -/
theorem repaired_direct_via_general : DEntails O1n O2 :=
  repaired_sound_ex O1n O2 R'
    (fun φ hφ => by
      simp only [R', Theory.ofList, List.mem_cons, List.mem_nil_iff, or_false] at hφ
      rcases hφ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (by decide) (by decide) (by decide)
    (repaired_fo R' (by simp [R', Theory.ofList]) (by simp [R', Theory.ofList]))

/-- Sanity check: the repaired theorem does not apply to the counterexample,
and it cannot: O1 has an anonymous individual. -/
theorem counterexample_not_anonFree : ¬ AnonFree O1 ∧ ¬ AnonFree O1s := by decide


end Repair
end OwlRlPr1
