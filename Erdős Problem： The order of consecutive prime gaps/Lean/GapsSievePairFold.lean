import GapsSievePairBase
open Finset
namespace Gaps.Sieve
noncomputable section
variable {K W N : ℕ} {i j : Fin K} {d : Fin K → ℕ}

theorem pair_box_update (hd : d ∈ box K W N) {u v : ℕ}
    (hu : u ∈ support W N) (hv : v ∈ support W N) :
    Function.update (Function.update d i u) j v ∈ box K W N := by
  simp only [box,Fintype.mem_piFinset] at hd ⊢
  intro k
  by_cases hj : k = j
  · subst k
    simpa
  by_cases hi : k = i
  · subst k
    simpa [Function.update_of_ne hj]
  simp [Function.update_of_ne hj, Function.update_of_ne hi,hd]

theorem pair_fold_bound (hn : 1 < N)
    {t : ℝ} 
    (upper : ∀ u ∈ support W N, ∀ v ∈ support W N,
      |y N (Function.update (Function.update d i u) j v)| ≤ pairG K N u * pairG K N v * t) :
    |pairCoeff W N i j d| ≤ pairCut W N (d i) * pairCut W N (d j) *
      (weightedMass W N (1/20) (varG K) * weightedMass W N (1/20) (varG K) * t) := by
  rw [pairCoeff,abs_mul,abs_of_nonneg (mul_nonneg (pairCut_nonneg _ _ _) (pairCut_nonneg _ _ _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pairCut_nonneg _ _ _) (pairCut_nonneg _ _ _))
  rw [← sum_pairG K W N hn, sum_mul, sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro u hu
  rw [mul_sum, sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro v hv
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (u.totient:ℝ)⁻¹ by positivity),
    abs_of_nonneg (show 0 ≤ (v.totient:ℝ)⁻¹ by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (upper u hu v hv) (by positivity)) (by positivity)) (by right; ring)

theorem pair_coeff_nonzero (h : pairCoeff W N i j d ≠ 0) :
    d i ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ∧ d j ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ∧
    ∃ u ∈ support W N, ∃ v ∈ support W N,
      y N (Function.update (Function.update d i u) j v) ≠ 0 := by
  refine ⟨by by_contra e; exact h (by simp only [pairCoeff,pairCut,if_neg e,zero_mul,mul_zero]),
    by by_contra e; exact h (by simp only [pairCoeff,pairCut,if_neg e,zero_mul,mul_zero]),?_⟩
  by_contra! bad
  apply h
  unfold pairCoeff
  apply mul_eq_zero_of_right
  exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => by rw [bad u hu v hv,zero_mul,zero_mul]
end
end Gaps.Sieve
