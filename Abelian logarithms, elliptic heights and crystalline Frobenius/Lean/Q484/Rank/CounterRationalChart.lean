import Q484.Rank.CounterModel
import Q484.TangentBase.Good

namespace Q484.Rank.CounterModel
open Q484.Geometry Q484.Curve Q484.TangentBase Q484.Spread CategoryTheory
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
variable [DecidableEq Ω] (M : CounterModel)

theorem rationalChart_origin :
    (powerBaseObject M.E).origin.left ≫ baseProj M.E.variety Ω =
      fieldSpecMap ℚ Ω ≫ M.E.origin.left := by
  have he : baseOrigin Ω M.E.origin = (powerBaseObject M.E).origin :=
    traceBaseOriginOne M.E
  exact (congrArg (fun x : fieldSource Ω ⟶ ambientBase M.E.variety Ω =>
    x.left ≫ baseProj M.E.variety Ω) he.symm).trans (baseOrigin_proj Ω M.E.origin)

theorem rationalChart {ρ : Type} [Fintype ρ] (C : M.E.parameters ρ)
    (hC : M.E.goodParameters C) :
    ∃ D : (powerBaseObject M.E).parameters ρ, (powerBaseObject M.E).goodParameters D ∧
      D = pullChart C (baseProj M.E.variety Ω) M.rationalChart_origin := by
  refine ⟨pullChart C (baseProj M.E.variety Ω) M.rationalChart_origin, ?_, rfl⟩
  exact chartGood_pull (B := (powerBaseObject M.E).variety) (d := (powerBaseObject M.E).origin)
    (baseProj M.E.variety Ω) M.rationalChart_origin
    (IsPullback.of_hasPullback M.E.variety.hom (fieldSpecMap ℚ Ω)) C hC

end Q484.Rank.CounterModel
