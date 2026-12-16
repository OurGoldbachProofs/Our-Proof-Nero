import Q484.Quant.Loss

namespace Q484.Division
open scoped NumberField

/-- At any ultrametric embedding, the integral coefficients used in the
division layer have norm at most one. -/
theorem integral_norm_le_one {F C : Type*} [Field F] [NumberField F]
    [NormedField C] [IsUltrametricDist C] (φ : F →+* C) (a : 𝓞 F) :
    ‖φ (algebraMap (𝓞 F) F a)‖ ≤ 1 := by
  apply Q484.Quant.integral_norm_le_one
  exact IsIntegral.map φ.toIntAlgHom (show IsIntegral ℤ (a : F) from a.property)

end Q484.Division
