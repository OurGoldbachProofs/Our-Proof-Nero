import Q484.Main.Moving
import Q484.Geometry.ChartGrids
import Mathlib

namespace Q484.Checker
open Lean Meta Elab Command

private def reviewType (decl : Name) (path : String) (ty : Expr)
    (value : Expr) (binder : String) (seen : List Name) (fuel : Nat) : MetaM Unit := do
  let env ← getEnv
  let head := ty.getAppFn.constName?.getD .anonymous
  let kind ← if ← isProp ty then pure "assumption" else
    forallTelescope ty fun _ result => do
      return if result.isProp then "predicate" else "data"
  let detail := (← ppExpr ty).pretty 160
  IO.println ("Q484_REVIEW " ++ (toJson [decl.toString, path, binder, kind, head.toString, detail]).compress)
  match fuel with
  | 0 => return
  | n+1 =>
    if seen.contains head then return
    let some idx := env.getModuleIdxFor? head | return
    let some owner := env.header.moduleNames[idx.toNat]? | return
    unless (`Q484).isPrefixOf owner do return
    let some info := getStructureInfo? env head | return
    for field in info.fieldNames do
      let proj ← mkProjection value field
      reviewType decl (path ++ "." ++ field.toString) (← inferType proj) proj "field" (head::seen) n

private def reviewTheorem (decl : Name) : CommandElabM Unit := do
  liftTermElabM do
    let ci ← getConstInfo decl
    forallTelescope ci.type fun xs goal => do
      for x in xs, i in [:xs.size] do
        let d ← x.fvarId!.getDecl
        let mode := if d.binderInfo.isInstImplicit then "instance"
          else if d.binderInfo.isExplicit then "explicit" else "implicit"
        reviewType decl (toString i ++ "." ++ d.userName.toString) d.type x mode [] 8
      IO.println ("Q484_REVIEW " ++ (toJson [decl.toString, "goal", (← ppExpr goal).pretty 160]).compress)

set_option maxHeartbeats 0
run_cmd reviewTheorem ``Q484.Main.moving_grid
run_cmd reviewTheorem ``Q484.Geometry.abelian_of_chart_and_grids
end Q484.Checker
