import Q484.HeightGrid.HKernel
import Q484.HeightGrid.HExp
namespace Q484.HeightGrid
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K]
variable {U A : PowerSeries K} {b : K} {B r : ℝ}

def hSection (U A : PowerSeries K) (b : K) : PowerSeries K :=
  hExpSeries (hLogKernel U A b)

theorem hSection_zero (U A : PowerSeries K) (b : K) : constantCoeff (hSection U A b) = 1 :=
  hExpSeries_constant (hLogKernel_zero U A b)

theorem hSection_deriv (b : K) (hu : constantCoeff U = 1) (ha : constantCoeff A = -1) :
    (X*U) * derivative (hSection U A b) =
      (derivative (X*U) - (X*U) * C b + A) * hSection U A b := by
  rw [hSection, hExpSeries_derivative (hLogKernel_zero U A b), ← hLogKernel_deriv b hu ha]
  ring

variable [IsUltrametricDist K]

theorem hLogKernel_bound (hu : constantCoeff U = 1)
    (hU : ∀ n, ‖U.coeff n‖ ≤ B^n) (hA : ∀ n, ‖A.coeff n‖ ≤ B^n)
    (hb : ‖b‖ ≤ B) (hB : 0 ≤ B) (hr : 0 < r)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) (n : ℕ) :
    ‖(hLogKernel U A b).coeff n‖ ≤ (B/r)^n := by
  have ht (m : ℕ) : ‖(hTail (derivative (X*U) + A)).coeff m‖ ≤ B * B^m := by
    rw [hTail, coeff_mk, map_add, coeff_derivative, coeff_succ_X_mul, ← pow_succ']
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le ((mul_le_of_le_one_right (norm_nonneg _)
      (by rw [← Nat.cast_add_one]; exact IsUltrametricDist.norm_natCast_le_one K _ :
        ‖((m+1 : ℕ) : K) + 1‖ ≤ 1)).trans (hU (m+1))) (hA (m+1))
  have hi (m : ℕ) : ‖(U⁻¹).coeff m‖ ≤ 1 * B^m := by
    rw [one_mul]; exact hSeries_inv_bound hu hU hB m
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff, hLogKernel_zero, norm_zero, pow_zero]; norm_num
  | succ n =>
    rw [hLogKernel, hPrimitive, coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      norm_div, div_pow]
    have hf : r^(n+1) ≤ ‖((n+1 : ℕ) : K)‖ := by
      have h := hfac (n+1)
      rw [Nat.factorial_succ, Nat.cast_mul, norm_mul] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K _))
    refine le_trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
      (div_le_div_of_nonneg_left (pow_nonneg hB (n+1)) (by positivity) hf)
    rw [sub_eq_add_neg, map_add, map_neg, pow_succ']
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    refine max_le (by simpa only [mul_one] using hCoeff_mul ht hi hB n) ?_
    cases n with
    | zero => simpa [coeff_C] using hb
    | succ n => simp [coeff_C] <;> positivity

theorem hSection_bound (hu : constantCoeff U = 1)
    (hU : ∀ n, ‖U.coeff n‖ ≤ B^n) (hA : ∀ n, ‖A.coeff n‖ ≤ B^n)
    (hb : ‖b‖ ≤ B) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) (n : ℕ) :
    ‖(hSection U A b).coeff n‖ ≤ (B/r/r)^n ∧
    ‖((hSection U A b)⁻¹).coeff n‖ ≤ (B/r/r)^n := by
  have hk := hLogKernel_bound hu hU hA hb hB hr hfac
  exact ⟨hExpSeries_bound (hLogKernel_zero U A b) hk (by positivity) hr hr1 hfac n,
    hExpSeries_inv_bound (hLogKernel_zero U A b) hk (by positivity) hr hr1 hfac n⟩

end
end Q484.HeightGrid
