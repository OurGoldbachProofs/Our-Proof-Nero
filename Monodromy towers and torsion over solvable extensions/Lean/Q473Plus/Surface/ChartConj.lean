import Q473Plus.Surface.ChartOperator

namespace Q473Plus.Surface
open NormedSpace
variable {p : ℕ} [Fact p.Prime]

theorem chart_exp_conj (F : (SurfaceEnd p)ˣ) (N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]))
    (small : rationalOperator p (Matrix.toLin'.symm N) ∈
      Metric.eball 0 (expSeries ℚ_[p] (SurfaceEnd p)).radius) :
    exp (chartOperator F N) =
      F.val * exp (rationalOperator p (Matrix.toLin'.symm N)) * (F⁻¹).val := by
  let f := MulSemiringAction.toRingHom _ (SurfaceEnd p) (ConjAct.toConjAct F)
  have hf : Continuous f := by
    change Continuous (fun X : SurfaceEnd p => F.val * X * (F⁻¹).val)
    exact (continuous_const.mul continuous_id).mul continuous_const
  exact (map_exp_of_mem_ball (𝕂 := ℚ_[p]) f hf _ small).symm

end Q473Plus.Surface
