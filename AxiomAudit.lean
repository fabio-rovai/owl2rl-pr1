import Lean
import OwlRlPr1

/-!
# Axiom audit

Walks every constant declared in a module under `OwlRlPr1` (theorems,
definitions, opaque constants, and any `axiom`) and fails the build if

* a module of the library declares an `axiom`, or
* a theorem or definition depends on an axiom outside
  `[propext, Classical.choice, Quot.sound]` (so `sorryAx` from `sorry` and
  `Lean.ofReduceBool` from `native_decide` both fail it).

Selection is by the module a constant is declared in, so auxiliary and
private constants are covered too. This library is in `defaultTargets`, so a
bare `lake build` runs it.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx]? with
    | some m => (`OwlRlPr1).isPrefixOf m
    | none => false
  | none => false

#eval show CoreM Unit from do
  let env ← getEnv
  let mut theorems := 0
  let mut defs := 0
  let mut bad := 0
  for (n, ci) in env.constants.toList do
    unless inLibrary env n do continue
    if ci matches .axiomInfo _ then
      IO.println s!"axiom audit: '{n}' is an axiom declared in the library"
      bad := bad + 1
      continue
    let isThm := ci matches .thmInfo _
    let isDef := ci matches .defnInfo _ || ci matches .opaqueInfo _
    unless isThm || isDef do continue
    if isThm then theorems := theorems + 1 else defs := defs + 1
    for a in (← collectAxioms n) do
      unless allowedAxioms.contains a do
        IO.println s!"axiom audit: '{n}' depends on '{a}'"
        bad := bad + 1
  if bad > 0 then
    throwError "axiom audit failed: {bad} problem(s)"
  IO.println s!"axiom audit: {theorems} theorems and {defs} definitions in OwlRlPr1.*, all within [propext, Classical.choice, Quot.sound]"
