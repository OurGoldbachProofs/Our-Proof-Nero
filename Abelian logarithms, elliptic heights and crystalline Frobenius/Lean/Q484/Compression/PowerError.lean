import Q484.Compression.ProperEntry

namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [DecidableEq σ]

private theorem power_error_size (s : Finset σ) (r : σ → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hr : ∀ i ∈ s, ‖r i‖ ≤ R) (n : ℕ) (d : σ →₀ ℕ) :
    ‖((∑ i ∈ s, C (r i) * X i)^n).coeff d‖ ≤ ((s.card : ℝ) * R)^n := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', Finset.sum_mul, coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, R * ((s.card : ℝ) * R)^n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc, coeff_C_mul, norm_mul, coeff_X_mul']
        apply mul_le_mul (hr i hi) _ (norm_nonneg _) hR
        split
        · exact ih _
        · rw [norm_zero]; positivity
      _ = _ := by simp [pow_succ', mul_assoc]

theorem restricted_power_error (s : Finset σ) (r r' : σ → ℂ) (R E : ℝ)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (hr : ∀ i ∈ s, ‖r i‖ ≤ R)
    (hr' : ∀ i ∈ s, ‖r' i‖ ≤ R) (he : ∀ i ∈ s, ‖r' i - r i‖ ≤ E)
    (n : ℕ) (d : σ →₀ ℕ) :
    ‖((∑ i ∈ s, C (r' i) * X i)^n).coeff d - ((∑ i ∈ s, C (r i) * X i)^n).coeff d‖ ≤
      (n : ℝ) * (max 1 ((s.card : ℝ) * R))^n * E := by
  let M := max 1 ((s.card : ℝ) * R)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hm : (s.card : ℝ) * R ≤ M := le_max_right _ _
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    have step (i : σ) (hi : i ∈ s) (a b : ℂ)
        (ha : ‖a‖ ≤ M^n) (hab : ‖b - a‖ ≤ (n : ℝ) * M^n * E) :
        ‖r' i * b - r i * a‖ ≤ R * (((n : ℝ) + 1) * M^n * E) := by
      rw [show r' i * b - r i * a = r' i * (b - a) + (r' i - r i) * a by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul (hr' i hi) hab (norm_nonneg _) hR₀)
        (mul_le_mul (he i hi) ha (norm_nonneg _) hE)).trans ?_
      calc
        _ ≤ R * (n * M^n * E) + R * (E * M^n) :=
          add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hR)
        _ = _ := by ring
    rw [pow_succ', pow_succ' (∑ i ∈ s, C (r i) * X i), Finset.sum_mul,
      Finset.sum_mul, coeff_sum, coeff_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, R * (((n : ℝ) + 1) * M^n * E) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc, mul_assoc (C (r i)), coeff_C_mul, coeff_C_mul,
          coeff_X_mul', coeff_X_mul']
        split
        · exact step i hi _ _ ((power_error_size s r R hR₀ hr n _).trans
            (pow_le_pow_left₀ (by positivity) hm n)) (ih _)
        · simp only [mul_zero, sub_self, norm_zero]; positivity
      _ = ((s.card : ℝ) * R) * (((n : ℝ) + 1) * M^n * E) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (s.card : ℝ) R]
      _ ≤ M * (((n : ℝ) + 1) * M^n * E) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; unfold M; ring

end Q484.Compression
