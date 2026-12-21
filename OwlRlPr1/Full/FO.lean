import OwlRlPr1.Full.RDF

/-!
# The first-order layer: FO(G), rules as sentences, and entailment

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
namespace Full

/-- Variables. `v "x"` is the rule variable `?x` of Tables 4-9; `i "z" k`
is the indexed variable `?z_k`; `cell tag k` is the fresh variable `z_k` of
Table 3 for the `LIST[...]` occurrence `tag` ("z2, ..., zn are fresh
variables that do not occur anywhere where the abbreviation is used", so a
separate constructor); `bn b` stands for blank node `b` in the existential
reading of a graph. -/
inductive Var where
  | v (name : String)
  | i (name : String) (k : Nat)
  | cell (tag : String) (k : Nat)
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

/-- The "then" part of a rule: a conjunction of atoms, or the propositional
symbol `false` ("The propositional symbol false is a special symbol denoting
contradiction: if it is derived, then the initial RDF graph was
inconsistent", Profiles §4.3), read as ⊥. -/
inductive Head where
  | atoms (l : List Atom)
  | bot
  deriving Repr

def Head.atomList : Head → List Atom
  | .atoms l => l
  | .bot => []

def Head.toFormula : Head → Formula
  | .atoms l => conjList (l.map Atom.toFormula)
  | .bot => .falsum

def Head.holds (M : Structure) (σ : Var → M.D) : Head → Prop
  | .atoms l => ∀ a ∈ l, a.holds M σ
  | .bot => False

/-- A rule `IF body THEN head`. "The rules are given as universally
quantified first-order implications over a ternary predicate T"; "The rules
that have empty "if" parts should be understood as being always applicable"
(an empty body is the empty conjunction, true). -/
structure Rule where
  body : List Atom
  head : Head
  deriving Repr

def Rule.vars (r : Rule) : List Var :=
  r.body.flatMap Atom.vars ++ r.head.atomList.flatMap Atom.vars

/-- The rule as a first-order sentence: the universal closure of
`body → head`. -/
def Rule.toFormula (r : Rule) : Formula :=
  alls r.vars (.imp (conjList (r.body.map Atom.toFormula)) r.head.toFormula)

/-- What the sentence says, read off semantically. -/
def Rule.Holds (M : Structure) (r : Rule) : Prop :=
  ∀ σ : Var → M.D, (∀ a ∈ r.body, a.holds M σ) → r.head.holds M σ

theorem Head.sat_toFormula {M : Structure} {σ : Var → M.D} :
    ∀ h : Head, h.toFormula.sat M σ ↔ h.holds M σ
  | .atoms _ => sat_conjList_atoms
  | .bot => Iff.rfl

theorem Rule.sat_toFormula (r : Rule) (M : Structure) (ρ : Var → M.D) :
    r.toFormula.sat M ρ ↔ r.Holds M := by
  simp only [Rule.toFormula, sat_alls, Formula.sat, sat_conjList_atoms, Head.sat_toFormula,
    Rule.Holds]
  have hb : ∀ σ, (∀ b ∈ r.body, b.holds M (override ρ σ r.vars)) ↔ ∀ b ∈ r.body, b.holds M σ := by
    intro σ
    constructor <;> intro h b hb' <;> have := h b hb' <;>
      first
      | (rwa [Atom.holds_override (fun v hv => by
          simp only [Rule.vars, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨b, hb', hv⟩)] at this)
      | (rwa [Atom.holds_override (fun v hv => by
          simp only [Rule.vars, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨b, hb', hv⟩)])
  have hh : ∀ σ, r.head.holds M (override ρ σ r.vars) ↔ r.head.holds M σ := by
    intro σ
    cases hhd : r.head with
    | bot => exact Iff.rfl
    | atoms l =>
      simp only [Head.holds]
      have hm : ∀ a ∈ l, ∀ v ∈ a.vars, v ∈ r.vars := fun a ha v hv => by
        simp only [Rule.vars, List.mem_append, List.mem_flatMap, hhd, Head.atomList]
        exact Or.inr ⟨a, ha, hv⟩
      constructor
      · intro h a ha; exact (Atom.holds_override (hm a ha)).1 (h a ha)
      · intro h a ha; exact (Atom.holds_override (hm a ha)).2 (h a ha)
  constructor
  · intro h σ hbody
    exact (hh σ).1 (h σ ((hb σ).2 hbody))
  · intro h τ hbody
    exact (hh τ).2 (h τ ((hb τ).1 hbody))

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

end Full
end OwlRlPr1
