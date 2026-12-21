import OwlRlPr1.Bridge.Closure

/-!
# Saturation (untrusted)

`saturate` computes the closure of a graph under the rule instances that
`noCheck` and `consCheck` check, by naive fixpoint iteration. Nothing here is
proved: it only proposes a graph, and the proved checkers decide whether the
graph is a countermodel. The executable uses it to complete a closure that
the engine left incomplete, and reports which triples it added.
-/

namespace OwlRlPr1
namespace Bridge

open Full Rules

/-- The head atoms of every instance that fires in the index. -/
def fire (I : Idx) (F : Nat) : List Full.Triple :=
  (instRules F).flatMap fun p =>
    match p.2.head with
    | .bot => []
    | .atoms l => (matchBody I p.2.body []).flatMap fun θ => l.map (gndA θ)

/-- The rule instances whose `false` head fires, by name. -/
def firedBot (I : Idx) (F : Nat) : List RuleName :=
  (instRules F).filterMap fun p =>
    match p.2.head with
    | .bot => if (matchBody I p.2.body []).isEmpty then none else some p.1
    | .atoms _ => none

/-- The triples the literal-ranging datatype rules require, by the table:
dt-type2, dt-eq and dt-diff. -/
def dtFacts (tab : LitTable) (L : List Literal) : List Full.Triple :=
  L.flatMap fun lt =>
    match tab.cls? lt with
    | some (some k) =>
      (rlDatatypes.filterMap fun dt =>
        match tab.ndt? dt with
        | some nd => if (dt == V.rdfsLiteral) || (nd && tab.inVS lt dt) then
            some ⟨.lit lt, typeN, .iri dt⟩ else none
        | none => none) ++
      (L.filterMap fun lt₂ =>
        match tab.cls? lt₂ with
        | some (some k₂) =>
          some (if k = k₂ then ⟨.lit lt, sameAsN, .lit lt₂⟩ else ⟨.lit lt, diffN, .lit lt₂⟩)
        | _ => none)
    | _ => []

/-- Remove duplicates, keeping the first occurrence. -/
def dedupT (l : List Full.Triple) : List Full.Triple := Id.run do
  let mut seen : Std.HashSet Full.Triple := {}
  let mut out : Array Full.Triple := #[]
  for t in l do
    unless seen.contains t do
      seen := seen.insert t
      out := out.push t
  return out.toList

/-- Saturate `C` under the rules, the datatype rules over the literals `L`,
for at most `fuel` rounds. `none` when the `rdf:rest` triples form a cycle or
the fuel runs out. -/
def saturate (tab : LitTable) (L : List Literal) : Nat → Graph → Option Graph
  | 0, _ => none
  | fuel + 1, C =>
    let I := Idx.build C
    match walkBound C with
    | none => none
    | some F =>
      let new := dedupT ((fire I F ++ dtFacts tab L).filter fun t => !I.mem t)
      if new.isEmpty then some C else saturate tab L fuel (C ++ new)

end Bridge
end OwlRlPr1
