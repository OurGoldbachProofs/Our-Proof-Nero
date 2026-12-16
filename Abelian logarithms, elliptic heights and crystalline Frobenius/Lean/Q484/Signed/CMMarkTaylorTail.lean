import Q484.Signed.CMMarkTaylorCoefficients

namespace Q484.Signed
open Filter

variable {F K : Type*} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (d : ℕ → F) (y : F) (z : K) (k : ℕ)
    {A B R : ℝ}

theorem cm_mark_taylor_layer (h : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n) (hy : ‖σ y‖ * B * (p : ℝ) * R ≤ 1)
    (hz : ‖z‖ ≤ R / 2) :
    ‖σ (cmMarkTaylorCoeff d y k h) * z^h‖ ≤ A * (B * (p : ℝ))^k * (1/2 : ℝ)^h := by
  rw [norm_mul, norm_pow]
  have hz' : ‖z‖ ≤ R * (1/2 : ℝ) := by simpa only [div_eq_mul_inv, one_mul] using hz
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz' h)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cm_mark_taylor_norm p σ d y k h hA hB hR hd hy)
    (by positivity)

variable [CompleteSpace K]

theorem cm_mark_taylor_summable (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n) (hy : ‖σ y‖ * B * (p : ℝ) * R ≤ 1)
    (hz : ‖z‖ ≤ R / 2) :
    Summable (fun h : ℕ => σ (cmMarkTaylorCoeff d y k h) * z^h) :=
  ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (A * (B * (p : ℝ))^k)).of_norm_bounded
      (fun h => cm_mark_taylor_layer p σ d y z k h hA hB hR hd hy hz)

theorem cm_mark_taylor_tail [IsUltrametricDist K] (L : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n) (hy : ‖σ y‖ * B * (p : ℝ) * R ≤ 1)
    (hz : ‖z‖ ≤ R / 2) :
    ‖(∑' h : ℕ, σ (cmMarkTaylorCoeff d y k h) * z^h) -
      ∑ h : Fin (L+1), σ (cmMarkTaylorCoeff d y k h.val) * z^h.val‖ ≤
      A * (B * (p : ℝ))^k * (1/2 : ℝ)^(L+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun h => σ (cmMarkTaylorCoeff d y k h) * z^h)]
  have hs := (hasSum_nat_add_iff' (L+1)).mpr
    (cm_mark_taylor_summable p σ d y z k hA hB hR hd hy hz).hasSum
  apply le_of_tendsto hs.tendsto_sum_nat.norm
  refine Eventually.of_forall fun m => ?_
  induction m with
  | zero => rw [Finset.sum_range_zero, norm_zero]; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    refine (cm_mark_taylor_layer p σ d y z k _ hA hB hR hd hy hz).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)

end Q484.Signed
