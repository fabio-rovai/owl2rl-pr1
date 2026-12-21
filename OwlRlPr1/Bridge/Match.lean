import OwlRlPr1.Full.Complete.Theorem
import Std.Data.HashSet

/-!
# Rule matching over a finite graph, and the Herbrand structure of a graph

The no-side checker reads a finite graph `C` as a first-order structure: the
domain is `Node`, every constant denotes itself, and `T(s, p, o)` holds exactly
when `⟨s, p, o⟩` is a triple of `C` (`herb`). A rule then holds in that
structure exactly when every assignment of nodes to its variables that puts
the body in `C` also puts the head in `C`, or, for a `false` head, when no
assignment puts the body in `C`.

`matchBody` enumerates the assignments that put a body in `C` by joining the
body atoms left to right against candidate triples (`Idx.cands`), and
`ruleOK` checks the head under each of them. `ruleOK_holds` proves that an
accepted rule holds in the Herbrand structure: the matcher is complete for
every assignment (`matchBody_complete`), and the head is checked under a
substitution that binds each head variable to its value (the range check in
`ruleOK`).

The candidate lists come from an index that is not trusted: `Idx.OK` says
that every triple of `C` is in the bucket of its subject, predicate and
object, and `Idx.check` decides it. `mem` is the membership test of `C`.
-/

set_option linter.constructorNameAsVariable false

namespace OwlRlPr1
namespace Bridge

open Full

deriving instance Hashable for IRI
deriving instance Hashable for Literal
deriving instance Hashable for BNode
deriving instance Hashable for Node
deriving instance Hashable for Full.Triple

/-! ## The Herbrand structure of a membership test -/

/-- The structure whose domain is `Node`, whose constants denote themselves
and whose `T` is the membership test `mem`. -/
@[reducible] def herb (mem : Full.Triple → Bool) : Structure where
  D := Node
  T s p o := mem ⟨s, p, o⟩ = true
  const n := n

/-- The node a term denotes under an assignment of nodes. -/
def evalN (σ : Var → Node) : Term → Node
  | .var v => σ v
  | .const c => c

/-- The triple an atom denotes under an assignment of nodes. -/
def groundA (σ : Var → Node) (a : Atom) : Full.Triple := ⟨evalN σ a.s, evalN σ a.p, evalN σ a.o⟩

theorem eval_herb (mem : Full.Triple → Bool) (σ : Var → Node) :
    ∀ t : Term, t.eval (herb mem) σ = evalN σ t
  | .var _ => rfl
  | .const _ => rfl

theorem holds_herb {mem : Full.Triple → Bool} {σ : Var → Node} {a : Atom} :
    a.holds (herb mem) σ ↔ mem (groundA σ a) = true := by
  simp only [Atom.holds, groundA, eval_herb mem]

/-! ## Substitutions -/

/-- A finite partial assignment of nodes to variables. -/
abbrev Subst := List (Var × Node)

def Subst.get : Subst → Var → Option Node
  | [], _ => none
  | (w, n) :: θ, v => if w = v then some n else Subst.get θ v

/-- `θ` agrees with the total assignment `σ` where it is defined. -/
def Subst.Agree (θ : Subst) (σ : Var → Node) : Prop := ∀ v n, θ.get v = some n → σ v = n

/-- `θ'` keeps every binding of `θ`. -/
def Subst.Ext (θ θ' : Subst) : Prop := ∀ v n, θ.get v = some n → θ'.get v = some n

theorem Subst.Ext.refl (θ : Subst) : θ.Ext θ := fun _ _ h => h

theorem Subst.Ext.trans {θ₁ θ₂ θ₃ : Subst} (h₁ : θ₁.Ext θ₂) (h₂ : θ₂.Ext θ₃) : θ₁.Ext θ₃ :=
  fun v n h => h₂ v n (h₁ v n h)

theorem Subst.agree_nil (σ : Var → Node) : Subst.Agree [] σ := fun _ _ h => nomatch h

theorem Subst.get_cons_self (θ : Subst) (v : Var) (n : Node) : Subst.get ((v, n) :: θ) v = some n := by
  simp [Subst.get]

/-- The node a term resolves to under `θ`, when it does. -/
def resolveT (θ : Subst) : Term → Option Node
  | .const c => some c
  | .var v => θ.get v

/-- The node a term denotes under `θ`, with a default for an unbound
variable (never used: `ruleOK` checks that head variables are bound). -/
def gndT (θ : Subst) : Term → Node
  | .const c => c
  | .var v => (θ.get v).getD (.iri (.user ""))

def gndA (θ : Subst) (a : Atom) : Full.Triple := ⟨gndT θ a.s, gndT θ a.p, gndT θ a.o⟩

/-- Match a term against a node, extending `θ`. -/
def matchTerm (θ : Subst) : Term → Node → Option Subst
  | .const c, n => if c = n then some θ else none
  | .var v, n =>
    match θ.get v with
    | some m => if m = n then some θ else none
    | none => some ((v, n) :: θ)

def matchAtom (θ : Subst) (a : Atom) (t : Full.Triple) : Option Subst :=
  (matchTerm θ a.s t.s).bind fun θ₁ => (matchTerm θ₁ a.p t.p).bind fun θ₂ => matchTerm θ₂ a.o t.o

theorem matchTerm_ext {θ θ' : Subst} {t : Term} {n : Node} (h : matchTerm θ t n = some θ') :
    θ.Ext θ' := by
  cases t with
  | const c =>
    simp only [matchTerm] at h
    split at h
    · cases h; exact Subst.Ext.refl _
    · cases h
  | var v =>
    simp only [matchTerm] at h
    split at h
    · split at h
      · cases h; exact Subst.Ext.refl _
      · cases h
    · rename_i hv
      cases h
      intro w m hw
      simp only [Subst.get]
      split
      · rename_i hwv; subst hwv; rw [hv] at hw; cases hw
      · exact hw

/-- Completeness of term matching: if `θ` agrees with `σ` and `t` denotes
`n` under `σ`, matching succeeds, agrees with `σ`, and binds the variables
of `t` to their values. -/
theorem matchTerm_complete {θ : Subst} {σ : Var → Node} (hθ : θ.Agree σ) :
    ∀ (t : Term), ∃ θ', matchTerm θ t (evalN σ t) = some θ' ∧
      θ'.Agree σ ∧ ∀ v ∈ t.vars, θ'.get v = some (σ v)
  | .const c => ⟨θ, by simp [matchTerm, evalN], hθ, by simp [Term.vars]⟩
  | .var v => by
    cases hv : θ.get v with
    | some m =>
      have hm : σ v = m := hθ v m hv
      refine ⟨θ, ?_, hθ, ?_⟩
      · show (match θ.get v with
          | some m => if m = σ v then some θ else none
          | none => some ((v, σ v) :: θ)) = some θ
        rw [hv]; exact if_pos hm.symm
      · intro w hw
        simp only [Term.vars, List.mem_singleton] at hw
        subst hw; rw [hv, hm]
    | none =>
      refine ⟨(v, σ v) :: θ, by simp [matchTerm, hv, evalN], ?_, ?_⟩
      · intro w n hw
        simp only [Subst.get] at hw
        split at hw
        · rename_i hvw; subst hvw; cases hw; rfl
        · exact hθ w n hw
      · intro w hw
        simp only [Term.vars, List.mem_singleton] at hw
        subst hw; exact Subst.get_cons_self _ _ _

theorem matchAtom_ext {θ θ' : Subst} {a : Atom} {t : Full.Triple} (h : matchAtom θ a t = some θ') :
    θ.Ext θ' := by
  simp only [matchAtom, Option.bind_eq_some_iff] at h
  obtain ⟨θ₁, h₁, θ₂, h₂, h₃⟩ := h
  exact (matchTerm_ext h₁).trans ((matchTerm_ext h₂).trans (matchTerm_ext h₃))

theorem matchAtom_complete {θ : Subst} {σ : Var → Node} (hθ : θ.Agree σ) (a : Atom) :
    ∃ θ', matchAtom θ a (groundA σ a) = some θ' ∧ θ'.Agree σ ∧
      ∀ v ∈ a.vars, θ'.get v = some (σ v) := by
  obtain ⟨θ₁, h₁, hθ₁, hv₁⟩ := matchTerm_complete hθ a.s
  obtain ⟨θ₂, h₂, hθ₂, hv₂⟩ := matchTerm_complete hθ₁ a.p
  obtain ⟨θ₃, h₃, hθ₃, hv₃⟩ := matchTerm_complete hθ₂ a.o
  refine ⟨θ₃, ?_, hθ₃, ?_⟩
  · simp only [matchAtom, groundA, h₁, Option.bind_some, h₂, h₃]
  · have e₂ := matchTerm_ext h₂
    have e₃ := matchTerm_ext h₃
    intro v hv
    simp only [Atom.vars, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact e₃ v _ (e₂ v _ (hv₁ v hv))
    · exact e₃ v _ (hv₂ v hv)
    · exact hv₃ v hv

/-! ## The index -/

/-- An index of a finite graph: its triples, a membership test, and buckets
by subject, predicate and object. -/
structure Idx where
  all : List Full.Triple
  mem : Full.Triple → Bool
  byS : Node → List Full.Triple
  byP : Node → List Full.Triple
  byO : Node → List Full.Triple

/-- What the matcher needs of an index. -/
def Idx.OK (I : Idx) : Prop :=
  ∀ t, I.mem t = true → t ∈ I.all ∧ t ∈ I.byS t.s ∧ t ∈ I.byP t.p ∧ t ∈ I.byO t.o

/-- The candidates for an atom under `θ`: the bucket of the first resolved
position (subject, then object, then predicate), else every triple. -/
def Idx.cands (I : Idx) (θ : Subst) (a : Atom) : List Full.Triple :=
  match resolveT θ a.s, resolveT θ a.o, resolveT θ a.p with
  | some n, _, _ => I.byS n
  | none, some n, _ => I.byO n
  | none, none, some n => I.byP n
  | none, none, none => I.all

theorem resolve_eq {θ : Subst} {σ : Var → Node} (hθ : θ.Agree σ) {t : Term} {n : Node}
    (h : resolveT θ t = some n) : evalN σ t = n := by
  cases t with
  | const c => simp only [resolveT, Option.some.injEq] at h; exact h
  | var v => exact hθ v n h

theorem Idx.mem_cands {I : Idx} (hI : I.OK) {θ : Subst} {σ : Var → Node} (hθ : θ.Agree σ)
    {a : Atom} (hm : I.mem (groundA σ a) = true) : groundA σ a ∈ I.cands θ a := by
  obtain ⟨hall, hs, hp, ho⟩ := hI _ hm
  unfold Idx.cands
  cases h1 : resolveT θ a.s with
  | some n => simp only; rw [← resolve_eq hθ h1]; exact hs
  | none =>
    cases h2 : resolveT θ a.o with
    | some n => simp only; rw [← resolve_eq hθ h2]; exact ho
    | none =>
      cases h3 : resolveT θ a.p with
      | some n => simp only; rw [← resolve_eq hθ h3]; exact hp
      | none => exact hall

/-! ## Matching a body -/

def matchBody (I : Idx) : List Atom → Subst → List Subst
  | [], θ => [θ]
  | a :: as, θ => (I.cands θ a).flatMap fun t =>
      match matchAtom θ a t with
      | some θ' => matchBody I as θ'
      | none => []

/-- Completeness of body matching: every assignment that puts the body in
the graph is found, as a substitution that agrees with it and binds every
body variable. -/
theorem matchBody_complete {I : Idx} (hI : I.OK) {σ : Var → Node} :
    ∀ (as : List Atom) (θ : Subst), θ.Agree σ → (∀ a ∈ as, I.mem (groundA σ a) = true) →
      ∃ θ' ∈ matchBody I as θ, θ'.Agree σ ∧ θ.Ext θ' ∧
        ∀ a ∈ as, ∀ v ∈ a.vars, θ'.get v = some (σ v)
  | [], θ, hθ, _ => ⟨θ, List.mem_singleton_self _, hθ, Subst.Ext.refl _, by simp⟩
  | a :: as, θ, hθ, hall => by
    obtain ⟨θ₁, h₁, hθ₁, hv₁⟩ := matchAtom_complete hθ a
    obtain ⟨θ', hm, hθ', he, hv⟩ :=
      matchBody_complete hI as θ₁ hθ₁ (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    refine ⟨θ', ?_, hθ', (matchAtom_ext h₁).trans he, ?_⟩
    · simp only [matchBody, List.mem_flatMap]
      refine ⟨groundA σ a, I.mem_cands hI hθ (hall a (List.mem_cons_self ..)), ?_⟩
      rw [h₁]; exact hm
    · intro b hb v hvb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact he v _ (hv₁ v hvb)
      · exact hv b hb v hvb

/-! ## Checking a rule -/

/-- The variables of a body. -/
def bodyVars (r : Rule) : List Var := r.body.flatMap Atom.vars

/-- Every head variable occurs in the body. -/
def rangeOK (r : Rule) : Bool := r.head.atomList.all fun a => a.vars.all fun v => (bodyVars r).contains v

/-- A rule holds in the graph: no match of a `false` body, and the head of
every match is in the graph. -/
def ruleOK (I : Idx) (r : Rule) : Bool :=
  match r.head with
  | .bot => (matchBody I r.body []).isEmpty
  | .atoms l => rangeOK r && (matchBody I r.body []).all fun θ => l.all fun a => I.mem (gndA θ a)

theorem gndT_eq {θ : Subst} {σ : Var → Node} {t : Term}
    (hb : ∀ v ∈ t.vars, θ.get v = some (σ v)) : gndT θ t = evalN σ t := by
  cases t with
  | const c => rfl
  | var v => simp [gndT, hb v (by simp [Term.vars]), evalN]

theorem gndA_eq {θ : Subst} {σ : Var → Node} {a : Atom}
    (hb : ∀ v ∈ a.vars, θ.get v = some (σ v)) : gndA θ a = groundA σ a := by
  simp only [gndA, groundA]
  rw [gndT_eq (fun v hv => hb v (by simp [Atom.vars, hv])),
    gndT_eq (fun v hv => hb v (by simp [Atom.vars, hv])),
    gndT_eq (fun v hv => hb v (by simp [Atom.vars, hv]))]

/-- An accepted rule holds in the Herbrand structure of the index. -/
theorem ruleOK_holds {I : Idx} (hI : I.OK) {r : Rule} (h : ruleOK I r = true) :
    r.Holds (herb I.mem) := by
  intro σ hbody
  have hb : ∀ a ∈ r.body, I.mem (groundA σ a) = true := fun a ha => holds_herb.1 (hbody a ha)
  obtain ⟨θ, hθm, hθ, -, hv⟩ := matchBody_complete hI r.body [] (Subst.agree_nil σ) hb
  unfold ruleOK at h
  cases hh : r.head with
  | bot =>
    rw [hh] at h
    simp only [List.isEmpty_iff] at h
    rw [h] at hθm; exact absurd hθm (List.not_mem_nil)
  | atoms l =>
    rw [hh] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hr, hall⟩ := h
    intro a ha
    apply holds_herb.2
    have hbound : ∀ v ∈ a.vars, θ.get v = some (σ v) := by
      intro v hva
      have : (bodyVars r).contains v = true := by
        simp only [rangeOK, List.all_eq_true, hh, Head.atomList] at hr
        exact hr a ha v hva
      simp only [bodyVars, List.contains_iff_mem, List.mem_flatMap] at this
      obtain ⟨b, hb', hvb⟩ := this
      exact hv b hb' v hvb
    rw [← gndA_eq hbound]
    exact hall θ hθm a ha

/-! ## Building and checking an index -/

/-- The index of a list of triples. The buckets are computed by an untrusted
fold; `Idx.check` decides `Idx.OK` for the result. -/
def Idx.build (C : List Full.Triple) : Idx :=
  let set := Std.HashSet.ofList C
  let add (m : Std.HashMap Node (List Full.Triple)) (k : Node) (t : Full.Triple) :=
    m.insert k (t :: m.getD k [])
  let mS := C.foldl (fun m t => add m t.s t) ∅
  let mP := C.foldl (fun m t => add m t.p t) ∅
  let mO := C.foldl (fun m t => add m t.o t) ∅
  { all := C, mem := fun t => set.contains t,
    byS := fun n => mS.getD n [], byP := fun n => mP.getD n [], byO := fun n => mO.getD n [] }

/-- The decidable form of `Idx.OK` for an index whose membership test is
that of `all`. -/
def Idx.check (I : Idx) : Bool :=
  I.all.all fun t => (I.byS t.s).contains t && (I.byP t.p).contains t && (I.byO t.o).contains t

theorem Idx.build_mem (C : List Full.Triple) (t : Full.Triple) :
    (Idx.build C).mem t = true ↔ t ∈ C := by
  simp [Idx.build, Std.HashSet.contains_ofList]

theorem Idx.build_all (C : List Full.Triple) : (Idx.build C).all = C := rfl

theorem Idx.ok_of_check {C : List Full.Triple} (h : (Idx.build C).check = true) :
    (Idx.build C).OK := by
  intro t ht
  have htC : t ∈ C := (Idx.build_mem C t).1 ht
  simp only [Idx.check, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hs, hp⟩, ho⟩ := h t (by rw [Idx.build_all]; exact htC)
  exact ⟨by rw [Idx.build_all]; exact htC, hs, hp, ho⟩

end Bridge
end OwlRlPr1
