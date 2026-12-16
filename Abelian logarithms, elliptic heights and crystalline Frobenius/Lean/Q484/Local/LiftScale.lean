import Q484.Local.LiftProduct

namespace Q484.Local

variable {K : Type*} [NormedField K]

/-- L is log₂ p. The normalization absorbs the change to natural logs. -/
theorem liftScaleIntegral {π x : K} {L H : ℝ} (hL : 0 < L)
    (hp : ‖π‖ = Real.exp (-L * Real.log 2)) (hx : ‖x‖ ≤ (2 : ℝ) ^ H) :
    ‖π ^ ⌈H / L⌉₊ * x‖ ≤ 1 := by
  have hc := (div_le_iff₀ hL).mp (Nat.le_ceil (H / L))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [norm_mul, norm_pow, hp, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add,
    Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hc hlog.le]

theorem liftScalePrecision {π x : K} {L P : ℝ} (hL : 0 < L)
    (hp : ‖π‖ = Real.exp (-L * Real.log 2)) (e : ℕ)
    (hx : ‖x‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / L⌉₊ + 1)) :
    ‖x / π ^ (2 * e)‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  have hc := (div_le_iff₀ hL).mp (Nat.le_ceil (40 * P / L))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [norm_div, norm_pow, hp, ← Real.exp_nat_mul, div_le_iff₀ (Real.exp_pos _)]
  refine hx.trans ?_
  rw [hp, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc hlog.le, mul_pos hL hlog]

/-- Lines 1000–1015. A and B are already scaled. Approximation of each
integral factor by global entries is the separate arithmetic input. -/
theorem scaledProductPrecision {I J : Type*} [Fintype I] [Fintype J]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {π : K} {L P : ℝ} (hL : 0 < L)
    (hp : ‖π‖ = Real.exp (-L * Real.log 2)) (e : ℕ)
    (A A' : Matrix I J K) (B B' : Matrix J I K)
    (ha : ∀ i k, ‖A' i k‖ ≤ 1) (hb : ∀ k j, ‖B k j‖ ≤ 1)
    (da : ∀ i k, ‖A i k - A' i k‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / L⌉₊ + 1))
    (db : ∀ k j, ‖B k j - B' k j‖ ≤ ‖π‖ ^ (2 * e + ⌈40 * P / L⌉₊ + 1)) :
    (A' * B').rank ≤ Fintype.card J ∧
    ∀ i j, ‖(A * B - A' * B') i j / π ^ (2 * e)‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  obtain ⟨hr, hd⟩ := integral_product_lift ultra A A' B B'
    (pow_nonneg (norm_nonneg π) _) ha hb da db
  exact ⟨hr, fun i j => liftScalePrecision hL hp e (hd i j)⟩

end Q484.Local
