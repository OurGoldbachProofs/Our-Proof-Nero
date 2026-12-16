import Mathlib

namespace Q484.Checker
open Lean Elab Command

private def allowed (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def emitRow (fields : List String) : CommandElabM Unit := do
  IO.println ("Q484_AUDIT " ++ (toJson fields).compress)

private def returnsNat : Expr → Bool
  | .forallE _ _ body _ => returnsNat body
  | e => e.isConstOf ``Nat

/-- Only classify compiler implementations of a safe local constructor index.
    The source preflight separately rejects explicit unsafe declarations. -/
private def ctorImplementation (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo impl := ci | return false
  let .str base "_impl" := impl.name | return false
  let .str parentName "ctorIdx" := base | return false
  let some (.inductInfo ind) := env.find? parentName | return false
  let some (.defnInfo safeDef) := env.find? base | return false
  let some owner := env.getModuleIdxFor? impl.name | return false
  return !ind.isUnsafe && ind.ctors.length > 1 &&
    env.getModuleIdxFor? base == some owner &&
    env.getModuleIdxFor? parentName == some owner &&
    !((ConstantInfo.defnInfo safeDef).isUnsafe) &&
    safeDef.type == impl.type && returnsNat impl.type &&
    safeDef.value.getUsedConstants.contains (Name.str parentName "casesOn")

def auditModule (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == target)
    | throwError "audit target not imported: {target}"
  let some data := env.header.moduleData[idx]?
    | throwError "missing module data: {target}"
  let mut failures : Nat := 0
  for ci in data.constants do
    let deps ← collectAxioms ci.name
    let status :=
      if deps.contains ``sorryAx then "SORRY"
      else if ci.isUnsafe && deps.isEmpty && ctorImplementation env ci then "GENERATED_CTOR_IDX"
      else if ci.isUnsafe then "UNSAFE"
      else if !deps.all allowed then "AXIOM"
      else "PASS"
    if status != "PASS" && status != "GENERATED_CTOR_IDX" then failures := failures + 1
    emitRow (["decl", target.toString, ci.name.toString, status] ++
      (deps.toList.map fun n => n.toString))
  emitRow ["end", target.toString, toString data.constants.size, toString failures]
  if failures > 0 then
    throwError "{target}: {failures} rejected declarations"

end Q484.Checker
