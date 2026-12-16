import Q473Plus.Volume.SchemeFrames

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {J : Type} (V : J → X.Opens) [∀ j, Nonempty (V j)] [∀ j, Algebra ℂ Γ(X, V j)]
    {d : ℕ} (B : Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))
    (W : J → Module.Basis (Fin d) X.functionField (KaehlerDifferential ℂ X.functionField))
    (m : ℕ) (pole fixed : J → X.functionFieldˣ)

noncomputable def sourcePoleFrame (j : J) : X.functionFieldˣ :=
  (B.isUnit_det (W j)).unit ^ m * fixed j / pole j

theorem source_pole_coefficient
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)
    (s : X.functionField)
    (hs : s ∈ ⨅ j, LinearMap.range
      (genericSection X V (sourcePoleFrame X B W m pole fixed) j (hV j)))
    (j : J) :
    ∃ y : Γ(X, V j), s * (pole j : X.functionField) =
      B.det (W j) ^ m * ((fixed j : X.functionField) * X.germToFunctionField (V j) y) := by
  have hj : s ∈ LinearMap.range
      (genericSection X V (sourcePoleFrame X B W m pole fixed) j (hV j)) :=
    (iInf_le (fun k => LinearMap.range
      (genericSection X V (sourcePoleFrame X B W m pole fixed) k (hV k))) j) hs
  obtain ⟨y, hy⟩ := hj
  change (↑(sourcePoleFrame X B W m pole fixed j) : X.functionField) *
    X.germToFunctionField (V j) y = s at hy
  refine ⟨y, ?_⟩
  rw [← hy, sourcePoleFrame]
  simp only [div_eq_mul_inv, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [mul_right_comm, mul_assoc _ (↑((pole j)⁻¹) : X.functionField), Units.inv_mul, mul_one,
    mul_assoc]

end Q473Plus.Volume.Cartier
