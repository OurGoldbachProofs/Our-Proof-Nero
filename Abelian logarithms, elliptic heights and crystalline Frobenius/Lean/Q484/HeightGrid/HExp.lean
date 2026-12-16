import Mathlib

namespace Q484.HeightGrid

open PowerSeries

variable {K : Type*} [NormedField K] {f g : PowerSeries K} {A r : ℝ}

section
variable [IsUltrametricDist K]

theorem hSeries_mul_bound (hf : ∀ n, ‖coeff n f‖ ≤ A ^ n)
    (hg : ∀ n, ‖coeff n g‖ ≤ A ^ n) (hA : 0 ≤ A) (n : ℕ) :
    ‖coeff n (f * g)‖ ≤ A ^ n := by
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hA n)
  intro x hx
  rw [norm_mul]
  refine (mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) (pow_nonneg hA _)).trans ?_
  have hs : x.1 + x.2 = n := by simpa using hx
  rw [← pow_add, hs]

theorem hSeries_inv_bound (h0 : constantCoeff f = 1)
    (hf : ∀ n, ‖coeff n f‖ ≤ A ^ n) (hA : 0 ≤ A) (n : ℕ) :
    ‖coeff n f⁻¹‖ ≤ A ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv, h0, inv_one]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg hn, neg_one_mul, norm_neg]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hA n)
    intro x hx
    split_ifs with h
    · rw [norm_mul]
      refine (mul_le_mul (hf x.1) (ih x.2 h) (norm_nonneg _) (pow_nonneg hA _)).trans ?_
      have hs : x.1 + x.2 = n := by simpa using hx
      rw [← pow_add, hs]
    · rw [norm_zero]
      exact pow_nonneg hA _

theorem hSeries_pow_bound (hf : ∀ n, ‖coeff n f‖ ≤ A ^ n)
    (hA : 0 ≤ A) (k n : ℕ) : ‖coeff n (f ^ k)‖ ≤ A ^ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with h
    · simp [h]
    · rw [norm_zero]
      exact pow_nonneg hA _
  | succ k ih =>
    rw [pow_succ]
    exact hSeries_mul_bound ih hf hA n

end

variable [CharZero K]

noncomputable def hExpSeries (f : PowerSeries K) : PowerSeries K :=
  (PowerSeries.exp K).subst f

theorem hExpSeries_derivative (h0 : constantCoeff f = 0) :
    PowerSeries.derivative (hExpSeries f) = hExpSeries f * PowerSeries.derivative f := by
  unfold hExpSeries
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' h0), derivative_exp]

theorem hExpSeries_coeff (h0 : constantCoeff f = 0) (n : ℕ) :
    coeff n (hExpSeries f) =
      ∑ k ∈ Finset.range (n + 1), coeff n (f ^ k) / (k.factorial : K) := by
  rw [hExpSeries, coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have he (k : ℕ) : coeff k (PowerSeries.exp K) • coeff n (f ^ k) =
      coeff n (f ^ k) / (k.factorial : K) := by
    rw [coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv,
      mul_comm]
  simp only [he]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change k ∈ Finset.range (n + 1)
  rw [Finset.mem_range]
  by_contra! h
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  apply hk
  simp [hu, mul_pow, coeff_X_pow_mul', show ¬ k ≤ n by omega]

theorem hExpSeries_constant (h0 : constantCoeff f = 0) :
    constantCoeff (hExpSeries f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hExpSeries_coeff h0]
  simp

variable [IsUltrametricDist K]

theorem hExpSeries_bound (h0 : constantCoeff f = 0)
    (hf : ∀ n, ‖coeff n f‖ ≤ A ^ n) (hA : 0 ≤ A) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfac : ∀ n : ℕ, r ^ n ≤ ‖(n.factorial : K)‖) (n : ℕ) :
    ‖coeff n (hExpSeries f)‖ ≤ (A / r) ^ n := by
  rw [hExpSeries_coeff h0, div_pow]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  rw [norm_div]
  refine (div_le_div_of_nonneg_right (hSeries_pow_bound hf hA k n) (norm_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (pow_nonneg hA _) (pow_pos hr _)
    ((pow_le_pow_of_le_one hr.le hr1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
      (hfac k))

theorem hExpSeries_inv_bound (h0 : constantCoeff f = 0)
    (hf : ∀ n, ‖coeff n f‖ ≤ A ^ n) (hA : 0 ≤ A) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfac : ∀ n : ℕ, r ^ n ≤ ‖(n.factorial : K)‖) (n : ℕ) :
    ‖coeff n (hExpSeries f)⁻¹‖ ≤ (A / r) ^ n :=
  hSeries_inv_bound (hExpSeries_constant h0) (hExpSeries_bound h0 hf hA hr hr1 hfac)
    (div_nonneg hA hr.le) n

end Q484.HeightGrid
