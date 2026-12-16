import Q484.Curve.EllipticCoordinates
import Q484.Curve.GeometricEllipticEnd
import Q484.Curve.PointCM
import Q484.Curve.EllipticDimension

namespace Q484.Rank
open Q484.Curve Q484.Geometry Q484.TangentBase CategoryTheory Module
open scoped CategoryTheory.MonObj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

/-- Common geometric input for the examples on y² = x³ - x. -/
structure CounterModel [DecidableEq Ω] where
  E : AbelianVariety ℚ
  c : EllipticCoordinates E
  hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.t Ω)
  hE : finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1

namespace CounterModel
variable [DecidableEq Ω] (M : CounterModel)

theorem goodParameters :
    ∃ D : (powerBaseObject M.E).parameters (Fin 1), (powerBaseObject M.E).goodParameters D :=
  traceChartOfDim (powerBaseObject M.E) M.hE

theorem dimension : finrank ℚ (lieSpace M.E.variety M.E.origin) = 1 := by
  obtain ⟨D,hD⟩ := M.goodParameters
  exact ellipticDimension M.E D hD

theorem rationalParameters : ∃ C : M.E.parameters (Fin 1), M.E.goodParameters C :=
  traceChartOfDim M.E M.dimension

def ofRationalDimension (E : AbelianVariety ℚ) (c : EllipticCoordinates E)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E (c.t Ω))
    (h : finrank ℚ (lieSpace E.variety E.origin) = 1) : CounterModel where
  E := E
  c := c
  hi := hi
  hE := by
    obtain ⟨C,hC⟩ := traceChartOfDim E h
    have he : baseOrigin Ω E.origin = (powerBaseObject E).origin := traceBaseOriginOne E
    calc
      _ = finrank Ω (lieSpace (ambientBase E.variety Ω) (baseOrigin Ω E.origin)) :=
        congrArg (fun x : fieldSource Ω ⟶ ambientBase E.variety Ω =>
          finrank Ω (lieSpace (ambientBase E.variety Ω) x)) he.symm
      _ = 1 := by rw [(baseCoordinates Ω C hC).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end CounterModel
end
end Q484.Rank
