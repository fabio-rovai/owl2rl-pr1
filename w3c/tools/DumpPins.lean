import Lean
open Lean

/-!
Dump every structure declared in one module, with its fields and their
docstrings, as JSON on standard output. check.py --lean reads this, so the
gate sees the fields Lean elaborated rather than a text-level parse.

    lake env lean --run tools/DumpPins.lean W3CPinned.RBS
-/

def untranslatedName : Name := `W3CPinned.Untranslated

def main (args : List String) : IO UInt32 := do
  let [modStr] := args | do
    IO.eprintln "usage: DumpPins <Module>"
    return 2
  let mod := modStr.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {} (trustLevel := 1024)
  let some idx := env.getModuleIdx? mod | do
    IO.eprintln s!"module {mod} not found"
    return 2
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut out : Array Json := #[]
  for s in names do
    unless isStructure env s do continue
    let sdoc ← findDocString? env s
    let parents := (getStructureParentInfo env s).map (·.structName.toString)
    let mut fields : Array Json := #[]
    for f in getStructureFieldsFlattened env s (includeSubobjectFields := false) do
      let proj := s ++ f
      let doc ← findDocString? env proj
      let (declared, untr) := match env.find? proj with
        | some ci => (true, ci.type.getUsedConstants.contains untranslatedName)
        | none => (false, false)
      fields := fields.push <| Json.mkObj [
        ("name", Json.str f.toString),
        ("doc", match doc with | some d => Json.str d | none => Json.null),
        ("declared", Json.bool declared),
        ("untranslated", Json.bool untr)]
    out := out.push <| Json.mkObj [
      ("name", Json.str s.toString),
      ("doc", match sdoc with | some d => Json.str d | none => Json.null),
      ("parents", Json.arr (parents.map Json.str)),
      ("fields", Json.arr fields)]
  IO.println (Json.arr out).compress
  return 0
