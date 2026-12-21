import Lean
import OwlRlPr1

/-!
# Rule-name gate

`Full/Pinned/Rules.lean` has one field per rule, and check.py (w3c-pinned)
proves each field's docstring is the pinned cell text. This gate closes the
remaining link, between a pinned cell and the Lean rule its field states. For
each `(pin, name)` in `pinRules` it checks, in the elaborated environment,
that

* the field `T<k>.<pin>` exists and its docstring contains the line
  `c1: <label>` with `<label> = name.label`, the rule name as the table
  prints it;
* the field's type uses the rule constant `Rules.<name>` and no other rule
  constant;

and that every one of the 78 `RuleName`s occurs exactly once. The build fails
otherwise. This library is in `defaultTargets`.
-/

open Lean OwlRlPr1.Full

/-- The `Rules.*` constant of a rule name: the constructor's last component. -/
def ruleConst (nm : RuleName) : Name :=
  match (reprStr nm).splitOn "." |>.getLast? with
  | some s => (`OwlRlPr1.Full.Rules).str s
  | none => .anonymous

#eval show CoreM Unit from do
  let env ← getEnv
  let rules := RuleName.all.map ruleConst
  let mut bad : Nat := 0
  for (pin, nm) in Pinned.Rules.pinRules do
    let tbl := "T" ++ ((pin.drop 1).takeWhile (· != '_')).toString
    let field := ((`OwlRlPr1.Full.Pinned.Rules).str tbl).str pin
    let some ci := env.find? field
      | IO.println s!"pin gate: no field {field}"; bad := bad + 1; continue
    let doc ← findDocString? env field
    let line := s!"c1: {nm.label}"
    unless (doc.getD "").splitOn "\n" |>.any (fun l => l.trimAscii.toString == line) do
      IO.println s!"pin gate: {field} docstring has no line '{line}'"
      bad := bad + 1
    let used := ci.type.getUsedConstants
    unless used.contains (ruleConst nm) do
      IO.println s!"pin gate: {field} does not use {ruleConst nm}"
      bad := bad + 1
    for r in rules do
      if r != ruleConst nm && used.contains r then
        IO.println s!"pin gate: {field} also uses {r}"
        bad := bad + 1
  for nm in RuleName.all do
    let k := (Pinned.Rules.pinRules.filter (·.2 == nm)).length
    unless k == 1 do
      IO.println s!"pin gate: {nm.label} is pinned {k} times"
      bad := bad + 1
  if bad > 0 then throwError "pin gate failed: {bad} problem(s)"
  IO.println s!"pin gate: {Pinned.Rules.pinRules.length} rule fields, each with its table label and its rule"
