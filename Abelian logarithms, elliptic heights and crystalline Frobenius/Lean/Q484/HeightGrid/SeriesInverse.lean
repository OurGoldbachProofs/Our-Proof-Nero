import Q484.HeightGrid.SeriesBudget

namespace Q484.HeightGrid

variable {K : Type} [NormedField K]

theorem inverseLayer_identity (X c : K) (hc : c ≠ 0) (hu : c * X ≠ 1) (A : ℕ) :
    (X - c⁻¹)⁻¹ - (∑ n ∈ Finset.range A, -(c^(n+1) * X^n)) =
      c * (c * X)^A / (c * X - 1) := by
  have hd : c * X - 1 ≠ 0 := sub_ne_zero.mpr hu
  have eq : (X - c⁻¹)⁻¹ = c / (c * X - 1) := by
    rw [← inv_div, sub_div, mul_div_cancel_left₀ _ hc, one_div]
  have he : (∑ n ∈ Finset.range A, -(c^(n+1) * X^n)) =
      -c * ∑ n ∈ Finset.range A, (c * X)^n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [pow_succ, mul_pow]
    ring
  rw [eq, he, sub_eq_iff_eq_add, eq_comm]
  apply (eq_div_iff hd).mpr
  rw [add_mul, div_mul_cancel₀ _ hd, mul_assoc (-c), geom_sum_mul]
  ring

theorem inverseLayer_budget (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X c : K) (hc : c ≠ 0) {gain m P : ℝ} (hg : 0 < gain)
    (hp : 0 ≤ P) (hm : m ≤ P)
    (small : ‖c‖ ≤ (2 : ℝ)^m * (2 : ℝ)^(-gain))
    (radius : ‖c * X‖ ≤ (2 : ℝ)^(-gain)) :
    ‖(X - c⁻¹)⁻¹ -
      (∑ n ∈ Finset.range (seriesCutOrder gain P), -(c^(n+1) * X^n))‖ ≤
      (2 : ℝ)^(-40 * P) := by
  have hu := radius.trans_lt (gainRatio_lt_one hg)
  have hne : c * X ≠ 1 := by
    intro h
    rw [h, norm_one] at hu
    exact (lt_irrefl _ hu)
  have hd : 1 ≤ ‖c * X - 1‖ := by
    have h := ultra (c * X) (-(c * X - 1))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_one, norm_neg] at h
    exact (le_max_iff.mp h).resolve_left (not_le.mpr hu)
  rw [inverseLayer_identity X c hc hne, norm_div, norm_mul, norm_pow]
  refine (div_le_self (by positivity) hd).trans ?_
  refine (mul_le_mul small (pow_le_pow_left₀ (norm_nonneg _) radius _)
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_succ']
  exact seriesCutBudget hg hp hm (by positivity) le_rfl

theorem inverseLayer_sum [CompleteSpace K] (X c : K) (hc : c ≠ 0)
    (small : ‖c * X‖ < 1) :
    HasSum (fun n : ℕ => -(c^(n+1) * X^n)) (X - c⁻¹)⁻¹ := by
  have eq : (X - c⁻¹)⁻¹ = -c * (1 - c * X)⁻¹ := by
    rw [← div_eq_mul_inv, neg_div, ← div_neg, neg_sub,
      ← inv_div, sub_div, mul_div_cancel_left₀ _ hc, one_div]
  rw [eq]
  convert (hasSum_geometric_of_norm_lt_one small).mul_left (-c) using 1
  funext n
  rw [pow_succ, mul_pow]
  ring

end Q484.HeightGrid
