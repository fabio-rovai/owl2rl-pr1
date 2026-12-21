import Lean
import OwlRlPr1

/-!
# Axiom audit

Walks every constant declared in a module under `OwlRlPr1` (theorems,
definitions, opaque constants, and any `axiom`) and fails the build if

* a module of the library declares an `axiom`, or
* a theorem or definition depends on an axiom outside
  `[propext, Classical.choice, Quot.sound]` (so `sorryAx` from `sorry` and
  `Lean.ofReduceBool` from `native_decide` both fail it), or
* a `.lean` file under `OwlRlPr1/` is not a module of the build (so no module
  escapes the audit), or
* a theorem stated in the library (not a structure projection or generated
  lemma) has no `#print axioms` pin in `OwlRlPr1/Fragment/Pins.lean`,
  `OwlRlPr1/Full/Pins.lean` or `OwlRlPr1/Full/Complete/Pins.lean`.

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
  -- every source file is a module of the build
  let mut files := 0
  for f in (← System.FilePath.walkDir "OwlRlPr1") do
    unless f.extension == some "lean" do continue
    files := files + 1
    let mod := (f.withExtension "").components.foldl (fun n c => n.str c) Name.anonymous
    unless env.header.moduleNames.contains mod do
      IO.println s!"axiom audit: {f} is not imported by the build"
      bad := bad + 1
  -- every stated theorem has a pin
  let mut pinned : Std.HashSet String := {}
  for pf in ["OwlRlPr1/Fragment/Pins.lean", "OwlRlPr1/Full/Pins.lean",
      "OwlRlPr1/Full/Complete/Pins.lean", "OwlRlPr1/Bridge/Pins.lean"] do
    for l in (← IO.FS.readFile pf).splitOn "\n" do
      if l.startsWith "#print axioms " then
        pinned := pinned.insert ((l.drop 14).trimAscii.toString)
  let mut stated := 0
  for (n, ci) in env.constants.toList do
    unless inLibrary env n do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal || isPrivateName n || env.isProjectionFn n then continue
    let s := n.toString
    if s.endsWith ".injEq" || s.endsWith ".inj" || (s.splitOn "_sizeOf").length > 1 ||
      (s.splitOn ".eq_").length > 1 || (s.splitOn "match_").length > 1 then continue
    if (← findDeclarationRanges? n).isNone then continue
    stated := stated + 1
    unless pinned.contains s do
      IO.println s!"axiom audit: theorem '{n}' has no pin"
      bad := bad + 1
  if bad > 0 then
    throwError "axiom audit failed: {bad} problem(s)"
  IO.println s!"axiom audit: {theorems} theorems and {defs} definitions in OwlRlPr1.*, all within [propext, Classical.choice, Quot.sound]; {files} modules, all built; {stated} stated theorems, all pinned"
