import Mathlib

namespace Q484.Rank

theorem rationalDirections (p : ℕ) [Fact p.Prime] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (T : (ρ → ℚ_[p]) →L[ℚ_[p]] (ρ → ℚ_[p])) (S : Module.End ℚ (ρ → ℚ))
    (h : ∀ x : ρ → ℚ, T (fun i => algebraMap ℚ ℚ_[p] (x i)) =
      fun i => algebraMap ℚ ℚ_[p] (S x i)) :
    T = LinearMap.toContinuousLinearMap
      (Matrix.toLin' ((LinearMap.toMatrix' S).map (algebraMap ℚ ℚ_[p]))) := by
  have hm : LinearMap.toMatrix' T.toLinearMap =
      (LinearMap.toMatrix' S).map (algebraMap ℚ ℚ_[p]) := by
    ext i j
    have hj : (fun k => algebraMap ℚ ℚ_[p] ((Pi.single j 1 : ρ → ℚ) k)) =
        Pi.single j (1 : ℚ_[p]) := by
      funext k
      by_cases hk : k = j <;> simp [Pi.single_apply, hk]
    have he := h (Pi.single j 1)
    rw [hj] at he
    exact congrFun he i
  rw [← hm, Matrix.toLin'_toMatrix']
  rfl

end Q484.Rank
