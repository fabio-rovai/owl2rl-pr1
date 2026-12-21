import Lean
import OwlRlPr1.Bridge.Hyp
import OwlRlPr1.Bridge.Saturate
import OwlRlPr1.Bridge.Finding
import OwlRlPr1.Bridge.Guarded

/-!
Prints the pin file for the theorems stated in `OwlRlPr1/Bridge/`, in the
format of the other pin files. Run with `lake env lean scripts/bridge_pins.lean`
and write the output to `OwlRlPr1/Bridge/Pins.lean`. A helper, not part of the
build; the pins it writes are checked by `#guard_msgs` and by `AxiomAudit`.
-/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx]? | continue
    unless (`OwlRlPr1.Bridge).isPrefixOf m do continue
    if m == `OwlRlPr1.Bridge.Pins then continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal || isPrivateName n || env.isProjectionFn n then continue
    let s := n.toString
    if s.endsWith ".injEq" || s.endsWith ".inj" || (s.splitOn "_sizeOf").length > 1 ||
      (s.splitOn ".eq_").length > 1 || (s.splitOn "match_").length > 1 then continue
    if (← findDeclarationRanges? n).isNone then continue
    names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let axs := ((← collectAxioms n).qsort Name.lt).toList.map toString
    let msg := if axs.isEmpty then s!"'{n}' does not depend on any axioms"
      else s!"'{n}' depends on axioms: [{", ".intercalate axs}]"
    IO.println s!"/-- info: {msg} -/\n#guard_msgs in\n#print axioms {n}\n"
