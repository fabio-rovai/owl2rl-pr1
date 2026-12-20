import OwlRlPr1.Fragment.RDF

/-!
# The first-order layer: FO(G), the rules, and entailment

Profiles §4.3 (https://www.w3.org/TR/owl2-profiles/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules):
"The rules are given as universally quantified first-order implications over
a ternary predicate T. This predicate represents a generalization of RDF
triples in which bnodes and literals are allowed in all positions", and PR1
compares the two sides "under the standard first-order semantics".

This file is a deep embedding of exactly that: one ternary predicate symbol
`T`, a constant symbol for every RDF term (`Node`), variables, `∧`, `→`, `∀`,
`∃`, and Tarski satisfaction over an arbitrary nonempty domain. Entailment is
the textbook one: every structure and assignment satisfying the premises
satisfies the conclusion.

PR1 does not define `FO(·)` beyond "triples are represented using the T
predicate". Three readings of the blank nodes of a graph are formalised:
* `FOex`: blank nodes are existentially quantified variables, the standard
  reading of RDF (RDF Semantics: a graph with blank nodes is true if some
  assignment to them makes its triples true). This is the weakest premise.
* `FOsk`: blank nodes are Skolem constants.
* `FOfree`: blank nodes are free variables of the premise.
Each implies `FOex` (`FOsk_imp_FOex`, `FOfree_imp_FOex`), so an entailment
from `FOex` premises is an entailment under every reading. Conclusions are
always read with `FOex`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1

/-- Variables. The rule variables carry the names of Tables 3 to 5: `?c`,
`?u`, `?x`, `?y`, `?z`, `?s`, `?s'`, `?p`, `?p'`, `?o`, `?o'`; `key i` is
`?p(i+1)` and `val i` is `?z(i+1)` of prp-key; `cell i` is the fresh variable
`z(i+2)` of Table 3. `bn b` stands for blank node `b` in the existential
reading. -/
inductive Var where
  | c | u | x | y | z | s | s' | p | p' | o | o'
  | key (i : Nat)
  | val (i : Nat)
  | cell (i : Nat)
  | bn (b : BNode)
  deriving DecidableEq, Repr

/-- Terms: a variable, or the constant naming an RDF term. -/
inductive Term where
  | var (v : Var)
  | const (n : Node)
  deriving DecidableEq, Repr

/-- First-order formulas over the single ternary predicate `T`. -/
inductive Formula where
  | atom (s p o : Term)
  | verum
  | falsum
  | conj (φ ψ : Formula)
  | imp (φ ψ : Formula)
  | all (v : Var) (φ : Formula)
  | ex (v : Var) (φ : Formula)
  deriving Repr

/-- A first-order structure: a domain, the extension of `T`, and an
interpretation of every constant. The domain is nonempty because `const` is
total on the inhabited type `Node`. -/
structure Structure where
  D : Type
  T : D → D → D → Prop
  const : Node → D

def update {α : Type} (ρ : Var → α) (v : Var) (d : α) : Var → α :=
  fun w => if w = v then d else ρ w

def Term.eval (M : Structure) (ρ : Var → M.D) : Term → M.D
  | .var v => ρ v
  | .const n => M.const n

/-- Tarski satisfaction. -/
def Formula.sat (M : Structure) : Formula → (Var → M.D) → Prop
  | .atom s p o, ρ => M.T (s.eval M ρ) (p.eval M ρ) (o.eval M ρ)
  | .verum, _ => True
  | .falsum, _ => False
  | .conj φ ψ, ρ => φ.sat M ρ ∧ ψ.sat M ρ
  | .imp φ ψ, ρ => φ.sat M ρ → ψ.sat M ρ
  | .all v φ, ρ => ∀ d, φ.sat M (update ρ v d)
  | .ex v φ, ρ => ∃ d, φ.sat M (update ρ v d)

/-- A set of formulas. -/
abbrev Theory := Formula → Prop

def Theory.ofList (l : List Formula) : Theory := fun φ => φ ∈ l

/-- `{φ} ∪ Γ`. -/
def Theory.add (Γ : Theory) (φ : Formula) : Theory := fun ψ => ψ = φ ∨ Γ ψ

/-- First-order entailment. -/
def FOEntails (Γ : Theory) (φ : Formula) : Prop :=
  ∀ (M : Structure) (ρ : Var → M.D), (∀ ψ, Γ ψ → ψ.sat M ρ) → φ.sat M ρ

/-- Monotonicity: more premises never remove an entailment. -/
theorem FOEntails.mono {Γ Δ : Theory} {φ : Formula} (h : FOEntails Γ φ)
    (hsub : ∀ ψ, Γ ψ → Δ ψ) : FOEntails Δ φ :=
  fun M ρ hΔ => h M ρ fun ψ hψ => hΔ ψ (hsub ψ hψ)

/-- Replacing a premise by a stronger one keeps an entailment. -/
theorem FOEntails.strengthen {Γ : Theory} {φ ψ χ : Formula} (h : FOEntails (Γ.add φ) χ)
    (hψφ : ∀ (M : Structure) (ρ : Var → M.D), ψ.sat M ρ → φ.sat M ρ) :
    FOEntails (Γ.add ψ) χ := by
  intro M ρ hΓ
  apply h M ρ
  intro θ hθ
  rcases hθ with rfl | hθ
  · exact hψφ M ρ (hΓ ψ (Or.inl rfl))
  · exact hΓ θ (Or.inr hθ)

/-! ## Finite conjunctions and quantifier blocks -/

def conjList : List Formula → Formula
  | [] => .verum
  | φ :: l => .conj φ (conjList l)

def alls : List Var → Formula → Formula
  | [], φ => φ
  | v :: vs, φ => .all v (alls vs φ)

def exs : List Var → Formula → Formula
  | [], φ => φ
  | v :: vs, φ => .ex v (exs vs φ)

/-- `ρ` with the variables in `vs` sent by `τ`. -/
def override {α : Type} (ρ τ : Var → α) (vs : List Var) : Var → α :=
  fun w => if w ∈ vs then τ w else ρ w

theorem sat_conjList {M : Structure} {ρ : Var → M.D} :
    ∀ {l : List Formula}, (conjList l).sat M ρ ↔ ∀ φ ∈ l, φ.sat M ρ
  | [] => by simp [conjList, Formula.sat]
  | φ :: l => by simp [conjList, Formula.sat, sat_conjList]

theorem override_nil {α : Type} (ρ τ : Var → α) : override ρ τ [] = ρ := by
  funext w; simp [override]

theorem override_cons_self {α : Type} (ρ τ : Var → α) (v : Var) (vs : List Var) :
    override (update ρ v (τ v)) τ vs = override ρ τ (v :: vs) := by
  funext w
  by_cases h1 : w ∈ vs <;> by_cases h2 : w = v <;> simp_all [override, update]

theorem override_cons_upd {α : Type} (ρ τ : Var → α) (v : Var) (vs : List Var) (d : α) :
    override (update ρ v d) τ vs
      = override ρ (fun w => if w ∈ vs then τ w else d) (v :: vs) := by
  funext w
  by_cases h1 : w ∈ vs <;> by_cases h2 : w = v <;> simp_all [override, update]

theorem sat_alls {M : Structure} {φ : Formula} :
    ∀ {vs : List Var} {ρ : Var → M.D},
      (alls vs φ).sat M ρ ↔ ∀ τ, φ.sat M (override ρ τ vs)
  | [], ρ => by
    simp only [alls, override_nil]
    exact ⟨fun h _ => h, fun h => h ρ⟩
  | v :: vs, ρ => by
    simp only [alls, Formula.sat, sat_alls]
    constructor
    · intro h τ
      rw [← override_cons_self]
      exact h (τ v) τ
    · intro h d τ
      rw [override_cons_upd]
      exact h _

theorem sat_exs {M : Structure} {φ : Formula} :
    ∀ {vs : List Var} {ρ : Var → M.D},
      (exs vs φ).sat M ρ ↔ ∃ τ, φ.sat M (override ρ τ vs)
  | [], ρ => by
    simp only [exs, override_nil]
    exact ⟨fun h => ⟨ρ, h⟩, fun ⟨_, h⟩ => h⟩
  | v :: vs, ρ => by
    simp only [exs, Formula.sat, sat_exs]
    constructor
    · rintro ⟨d, τ, h⟩
      rw [override_cons_upd] at h
      exact ⟨_, h⟩
    · rintro ⟨τ, h⟩
      rw [← override_cons_self] at h
      exact ⟨τ v, τ, h⟩

/-! ## Atoms and rules -/

/-- A triple pattern `T(s, p, o)`. -/
structure Atom where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

def Atom.holds (M : Structure) (σ : Var → M.D) (a : Atom) : Prop :=
  M.T (a.s.eval M σ) (a.p.eval M σ) (a.o.eval M σ)

def Atom.toFormula (a : Atom) : Formula := .atom a.s a.p a.o

def Term.vars : Term → List Var
  | .var v => [v]
  | .const _ => []

def Atom.vars (a : Atom) : List Var := a.s.vars ++ a.p.vars ++ a.o.vars

theorem sat_conjList_atoms {M : Structure} {σ : Var → M.D} :
    ∀ {l : List Atom}, (conjList (l.map Atom.toFormula)).sat M σ ↔ ∀ a ∈ l, a.holds M σ
  | [] => by simp [conjList, Formula.sat]
  | a :: l => by
    simp [conjList, Formula.sat, sat_conjList_atoms, Atom.toFormula, Atom.holds]

theorem Term.eval_override {M : Structure} {ρ σ : Var → M.D} {vs : List Var} :
    ∀ {t : Term}, (∀ v ∈ t.vars, v ∈ vs) → t.eval M (override ρ σ vs) = t.eval M σ
  | .var v, h => by simp [Term.vars] at h; simp [Term.eval, override, h]
  | .const _, _ => rfl

theorem Atom.holds_override {M : Structure} {ρ σ : Var → M.D} {vs : List Var} {a : Atom}
    (h : ∀ v ∈ a.vars, v ∈ vs) : a.holds M (override ρ σ vs) ↔ a.holds M σ := by
  simp only [Atom.vars, List.mem_append] at h
  simp only [Atom.holds]
  rw [Term.eval_override (fun v hv => h v (Or.inl (Or.inl hv))),
      Term.eval_override (fun v hv => h v (Or.inl (Or.inr hv))),
      Term.eval_override (fun v hv => h v (Or.inr hv))]

/-- A rule `IF body THEN head`; the head is a conjunction (eq-ref has three
atoms). -/
structure Rule where
  body : List Atom
  head : List Atom
  deriving Repr

def Rule.vars (r : Rule) : List Var :=
  r.body.flatMap Atom.vars ++ r.head.flatMap Atom.vars

/-- The rule as a first-order sentence: the universal closure of
`body → head`. -/
def Rule.toFormula (r : Rule) : Formula :=
  alls r.vars (.imp (conjList (r.body.map Atom.toFormula)) (conjList (r.head.map Atom.toFormula)))

/-- What the sentence says, read off semantically. -/
def Rule.Holds (M : Structure) (r : Rule) : Prop :=
  ∀ σ : Var → M.D, (∀ a ∈ r.body, a.holds M σ) → ∀ a ∈ r.head, a.holds M σ

theorem Rule.sat_toFormula (r : Rule) (M : Structure) (ρ : Var → M.D) :
    r.toFormula.sat M ρ ↔ r.Holds M := by
  simp only [Rule.toFormula, sat_alls, Formula.sat, sat_conjList_atoms, Rule.Holds]
  constructor
  · intro h σ hb a ha
    have hbody : ∀ b ∈ r.body, b.holds M (override ρ σ r.vars) := by
      intro b hb'
      rw [Atom.holds_override (fun v hv => by
        simp only [Rule.vars, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨b, hb', hv⟩)]
      exact hb b hb'
    have := h σ hbody a ha
    rwa [Atom.holds_override (fun v hv => by
      simp only [Rule.vars, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hv⟩)] at this
  · intro h τ hb
    exact h _ hb

/-! ## FO(G) -/

/-- Blank node `b` becomes the variable `bn b`; every other node is a
constant. -/
def Node.toTermEx : Node → Term
  | .bnode b => .var (.bn b)
  | n => .const n

def Triple.atomEx (t : Triple) : Atom := ⟨t.s.toTermEx, t.p.toTermEx, t.o.toTermEx⟩

def Node.blanks : Node → List Var
  | .bnode b => [.bn b]
  | _ => []

def Triple.blanks (t : Triple) : List Var := t.s.blanks ++ t.p.blanks ++ t.o.blanks

def Graph.blanks (G : Graph) : List Var := G.flatMap Triple.blanks

/-- `FO(G)`, existential reading: `∃ blank nodes. ⋀ T(s, p, o)`. -/
def FOex (G : Graph) : Formula :=
  exs G.blanks (conjList (G.map fun t => t.atomEx.toFormula))

/-- `FO(G)`, Skolem reading: blank nodes are constants. -/
def Triple.atomSk (t : Triple) : Atom := ⟨.const t.s, .const t.p, .const t.o⟩

def FOsk (G : Graph) : Formula := conjList (G.map fun t => t.atomSk.toFormula)

/-- `FO(G)`, free-variable reading: blank nodes are free variables. -/
def FOfree (G : Graph) : Formula := conjList (G.map fun t => t.atomEx.toFormula)

/-- The value of an RDF term in `M` once blank nodes are sent by `β`. -/
def Structure.nodeVal (M : Structure) (β : BNode → M.D) : Node → M.D
  | .bnode b => β b
  | n => M.const n

/-- Every triple of `G` holds in `M` with blank nodes sent by `β`. -/
def Structure.GraphHolds (M : Structure) (β : BNode → M.D) (G : Graph) : Prop :=
  ∀ t ∈ G, M.T (M.nodeVal β t.s) (M.nodeVal β t.p) (M.nodeVal β t.o)

theorem Node.eval_toTermEx (M : Structure) (σ : Var → M.D) :
    ∀ n : Node, n.toTermEx.eval M σ = M.nodeVal (fun b => σ (.bn b)) n
  | .bnode _ => rfl
  | .iri _ => rfl
  | .rsv _ => rfl
  | .lit _ => rfl

theorem sat_atomList_ex {M : Structure} {σ : Var → M.D} {G : Graph} :
    (conjList (G.map fun t => t.atomEx.toFormula)).sat M σ ↔
      M.GraphHolds (fun b => σ (.bn b)) G := by
  have : (G.map fun t => t.atomEx.toFormula) = (G.map Triple.atomEx).map Atom.toFormula := by
    simp [List.map_map, Function.comp_def]
  rw [this, sat_conjList_atoms]
  simp [Structure.GraphHolds, Atom.holds, Triple.atomEx, Node.eval_toTermEx]

theorem sat_FOex {M : Structure} {ρ : Var → M.D} {G : Graph} :
    (FOex G).sat M ρ ↔ ∃ β, M.GraphHolds β G := by
  rw [FOex, sat_exs]
  simp only [sat_atomList_ex]
  constructor
  · rintro ⟨τ, h⟩
    exact ⟨_, h⟩
  · rintro ⟨β, h⟩
    refine ⟨fun v => match v with | .bn b => β b | w => ρ w, ?_⟩
    intro t ht
    have hmem : ∀ n : Node, (∀ v ∈ n.blanks, v ∈ t.blanks) →
        M.nodeVal (fun b => override ρ (fun v => match v with | .bn b => β b | w => ρ w)
          G.blanks (.bn b)) n = M.nodeVal β n := by
      intro n hn
      cases n with
      | bnode b =>
        have : Var.bn b ∈ G.blanks :=
          List.mem_flatMap.2 ⟨t, ht, hn _ (by simp [Node.blanks])⟩
        simp [Structure.nodeVal, override, this]
      | iri _ => rfl
      | rsv _ => rfl
      | lit _ => rfl
    have := h t ht
    rwa [hmem t.s (fun v hv => by simp [Triple.blanks, hv]),
         hmem t.p (fun v hv => by simp [Triple.blanks, hv]),
         hmem t.o (fun v hv => by simp [Triple.blanks, hv])]

theorem sat_FOsk {M : Structure} {ρ : Var → M.D} {G : Graph} :
    (FOsk G).sat M ρ ↔ M.GraphHolds (fun b => M.const (.bnode b)) G := by
  have : (G.map fun t => t.atomSk.toFormula) = (G.map Triple.atomSk).map Atom.toFormula := by
    simp [List.map_map, Function.comp_def]
  rw [FOsk, this, sat_conjList_atoms]
  have hv : ∀ n : Node, M.nodeVal (fun b => M.const (.bnode b)) n = M.const n := by
    intro n; cases n <;> rfl
  simp [Structure.GraphHolds, Atom.holds, Triple.atomSk, Term.eval, hv]

theorem sat_FOfree {M : Structure} {ρ : Var → M.D} {G : Graph} :
    (FOfree G).sat M ρ ↔ M.GraphHolds (fun b => ρ (.bn b)) G :=
  sat_atomList_ex

theorem FOsk_imp_FOex {G : Graph} (M : Structure) (ρ : Var → M.D) :
    (FOsk G).sat M ρ → (FOex G).sat M ρ :=
  fun h => sat_FOex.2 ⟨_, sat_FOsk.1 h⟩

theorem FOfree_imp_FOex {G : Graph} (M : Structure) (ρ : Var → M.D) :
    (FOfree G).sat M ρ → (FOex G).sat M ρ :=
  fun h => sat_FOex.2 ⟨_, sat_FOfree.1 h⟩

/-! ## The rules

Constants for the reserved IRIs, then the rules of Table 4 that have an atom
head, and prp-key of Table 5. -/

/-- The constant for a reserved IRI. -/
def rsv (r : Reserved) : Term := .const (.rsv r)

/-- eq-ref: `T(?s, ?p, ?o)` then `T(?s, owl:sameAs, ?s) T(?p, owl:sameAs, ?p)
T(?o, owl:sameAs, ?o)`. -/
def eqRef : Rule where
  body := [⟨.var .s, .var .p, .var .o⟩]
  head := [⟨.var .s, rsv .owlSameAs, .var .s⟩, ⟨.var .p, rsv .owlSameAs, .var .p⟩,
           ⟨.var .o, rsv .owlSameAs, .var .o⟩]

/-- eq-sym: `T(?x, owl:sameAs, ?y)` then `T(?y, owl:sameAs, ?x)`. -/
def eqSym : Rule where
  body := [⟨.var .x, rsv .owlSameAs, .var .y⟩]
  head := [⟨.var .y, rsv .owlSameAs, .var .x⟩]

/-- eq-trans: `T(?x, owl:sameAs, ?y) T(?y, owl:sameAs, ?z)` then
`T(?x, owl:sameAs, ?z)`. -/
def eqTrans : Rule where
  body := [⟨.var .x, rsv .owlSameAs, .var .y⟩, ⟨.var .y, rsv .owlSameAs, .var .z⟩]
  head := [⟨.var .x, rsv .owlSameAs, .var .z⟩]

/-- eq-rep-s: `T(?s, owl:sameAs, ?s') T(?s, ?p, ?o)` then `T(?s', ?p, ?o)`. -/
def eqRepS : Rule where
  body := [⟨.var .s, rsv .owlSameAs, .var .s'⟩, ⟨.var .s, .var .p, .var .o⟩]
  head := [⟨.var .s', .var .p, .var .o⟩]

/-- eq-rep-p: `T(?p, owl:sameAs, ?p') T(?s, ?p, ?o)` then `T(?s, ?p', ?o)`. -/
def eqRepP : Rule where
  body := [⟨.var .p, rsv .owlSameAs, .var .p'⟩, ⟨.var .s, .var .p, .var .o⟩]
  head := [⟨.var .s, .var .p', .var .o⟩]

/-- eq-rep-o: `T(?o, owl:sameAs, ?o') T(?s, ?p, ?o)` then `T(?s, ?p, ?o')`. -/
def eqRepO : Rule where
  body := [⟨.var .o, rsv .owlSameAs, .var .o'⟩, ⟨.var .s, .var .p, .var .o⟩]
  head := [⟨.var .s, .var .p, .var .o'⟩]

/-- prp-fp (Table 5): `T(?p, rdf:type, owl:FunctionalProperty) T(?x, ?p, ?y1)
T(?x, ?p, ?y2)` then `T(?y1, owl:sameAs, ?y2)`; `?y1` is `?y` and `?y2` is `?z`. -/
def prpFp : Rule where
  body := [⟨.var .p, rsv .rdfType, rsv .owlFunctionalProperty⟩,
           ⟨.var .x, .var .p, .var .y⟩, ⟨.var .x, .var .p, .var .z⟩]
  head := [⟨.var .y, rsv .owlSameAs, .var .z⟩]

/-- `LIST[h, ?p(i+1), ..., ?p(i+n)]`, Table 3:

    T(h, rdf:first, e1)  T(h, rdf:rest, z2)
    T(z2, rdf:first, e2) T(z2, rdf:rest, z3)
    ...
    T(zn, rdf:first, en) T(zn, rdf:rest, rdf:nil)

"where z2, ..., zn are fresh variables"; here they are `cell i, cell (i+1), ...`.
Table 3 is stated for n ≥ 1; `listAtoms h i 0` is empty and the n = 0 case is
handled by `keyListHead`. -/
def listAtoms : Term → Nat → Nat → List Atom
  | _, _, 0 => []
  | h, i, 1 => [⟨h, rsv .rdfFirst, .var (.key i)⟩, ⟨h, rsv .rdfRest, rsv .rdfNil⟩]
  | h, i, n + 2 =>
      ⟨h, rsv .rdfFirst, .var (.key i)⟩ :: ⟨h, rsv .rdfRest, .var (.cell i)⟩ ::
      listAtoms (.var (.cell i)) (i + 1) (n + 1)

/-- The object of the `owl:hasKey` atom: `?u` when the key has properties, and
`rdf:nil` (the empty list) when it has none. Keys with no property are
forbidden (Structural Spec §9.5), so the n = 0 instance never fires on a
graph `RDF(O)`; it is defined only so that `prpKey` is total. -/
def keyListHead : Nat → Term
  | 0 => rsv .rdfNil
  | _ + 1 => .var .u

/-- prp-key, the instance for keys with `n` properties (Table 5):

    T(?c, owl:hasKey, ?u)  LIST[?u, ?p1, ..., ?pn]
    T(?x, rdf:type, ?c)  T(?x, ?p1, ?z1) ... T(?x, ?pn, ?zn)
    T(?y, rdf:type, ?c)  T(?y, ?p1, ?z1) ... T(?y, ?pn, ?zn)
    then T(?x, owl:sameAs, ?y) -/
def prpKey (n : Nat) : Rule where
  body :=
    ⟨.var .c, rsv .owlHasKey, keyListHead n⟩ :: listAtoms (.var .u) 0 n ++
    ⟨.var .x, rsv .rdfType, .var .c⟩ :: (List.range n).map (fun i => ⟨.var .x, .var (.key i), .var (.val i)⟩) ++
    ⟨.var .y, rsv .rdfType, .var .c⟩ :: (List.range n).map (fun i => ⟨.var .y, .var (.key i), .var (.val i)⟩)
  head := [⟨.var .x, rsv .owlSameAs, .var .y⟩]

/-! ## The two rules the counterexample uses, read semantically -/

section
variable (M : Structure)

/-- The domain element named by a reserved IRI. -/
def Structure.r (r : Reserved) : M.D := M.const (.rsv r)

/-- prp-key for a one-property key, as a statement about domain elements. -/
theorem prpKey_one_apply (h : (prpKey 1).Holds M) (c u p x z y : M.D)
    (h1 : M.T c (M.r .owlHasKey) u) (h2 : M.T u (M.r .rdfFirst) p)
    (h3 : M.T u (M.r .rdfRest) (M.r .rdfNil))
    (h4 : M.T x (M.r .rdfType) c) (h5 : M.T x p z)
    (h6 : M.T y (M.r .rdfType) c) (h7 : M.T y p z) :
    M.T x (M.r .owlSameAs) y := by
  let σ : Var → M.D := fun
    | .c => c | .u => u | .x => x | .y => y | .key _ => p | .val _ => z | _ => x
  have := h σ (by
    intro a ha
    simp [prpKey, listAtoms, keyListHead, List.range, List.range.loop] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

/-- eq-rep-s, as a statement about domain elements. -/
theorem eqRepS_apply (h : eqRepS.Holds M) (s s' p o : M.D)
    (h1 : M.T s (M.r .owlSameAs) s') (h2 : M.T s p o) : M.T s' p o := by
  let σ : Var → M.D := fun
    | .s => s | .s' => s' | .p => p | .o => o | _ => s
  have := h σ (by
    intro a ha
    simp [eqRepS] at ha
    rcases ha with rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

/-- prp-fp, as a statement about domain elements. -/
theorem prpFp_apply (h : prpFp.Holds M) (p x y₁ y₂ : M.D)
    (h1 : M.T p (M.r .rdfType) (M.r .owlFunctionalProperty))
    (h2 : M.T x p y₁) (h3 : M.T x p y₂) : M.T y₁ (M.r .owlSameAs) y₂ := by
  let σ : Var → M.D := fun
    | .p => p | .x => x | .y => y₁ | .z => y₂ | _ => x
  have := h σ (by
    intro a ha
    simp [prpFp] at ha
    rcases ha with rfl | rfl | rfl <;> assumption)
  exact this _ (List.mem_singleton_self _)

end

end OwlRlPr1
