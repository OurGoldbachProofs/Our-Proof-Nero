import Q484.Spread.MarkedLog
import Q484.Spread.ChartModel

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] {A : AbelianVariety F} {U : VectorExtension A}
  {ρ : Type} [Fintype ρ]

/-- Scalar extension of the local chart does not require the larger
field to be algebraic. This includes the complete local field. -/
def localChart (L : Type) [Field L] [Algebra F L] (C : U.parameters ρ) :
    RegularChart (baseChange L U.total)
      ((baseChangeModel L U.total).up (fieldPointArrow F L ≫ U.origin)) ρ :=
  pullChart C (baseChangeModel L U.total).proj
    ((baseChangeModel L U.total).up_proj (fieldPointArrow F L ≫ U.origin))

theorem localChart_good (L : Type) [Field L] [Algebra F L] (C : U.parameters ρ)
    (hg : U.goodParameters C) : chartGood (localChart L C) := by
  exact ((baseChangeModel L U.total).chartGood_iff
    (d := (baseChangeModel L U.total).up (fieldPointArrow F L ≫ U.origin))
    ((baseChangeModel L U.total).up_proj (fieldPointArrow F L ≫ U.origin)) C).mpr hg

theorem towerChart_good (K L : Type) [Field K] [Field L] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Algebra K L] (C : U.parameters ρ)
    (hg : U.goodParameters C) :
    chartGood (localChart (U := baseChangeExtension K U) L (changeChart K C)) := by
  apply localChart_good
  exact ((baseChangeModel K U.total).vectorGoodParameters_iff
    (E := U) (D := baseChangeExtension K U)
    (origin_proj (U := U) (V := baseChangeExtension K U)
      (baseChangeModel K U.total) (baseChange_respectsAdd K U.total)) C).mpr hg

end
end Q484.Spread
