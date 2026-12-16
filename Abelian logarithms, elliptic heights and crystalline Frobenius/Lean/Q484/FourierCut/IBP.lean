import Mathlib

namespace Q484.FourierCut

open AddCircle

theorem periodic_iteratedDeriv_unit {f : ℝ → ℂ} (hp : Function.Periodic f 1) (q : ℕ) :
    Function.Periodic (iteratedDeriv q f) 1 := by
  induction q with
  | zero => simpa using hp
  | succ q ih =>
    rw [iteratedDeriv_succ]
    intro x
    rw [← deriv_comp_add_const, show (fun t => iteratedDeriv q f (t + 1)) =
      iteratedDeriv q f from funext ih]

theorem fourierCoeffOn_deriv_unit {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) (hp : Function.Periodic f 1) (n : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) (deriv f) n =
      (2 * (Real.pi : ℂ) * Complex.I * n) * fourierCoeffOn zero_lt_one f n := by
  have he : f 1 = f 0 := by simpa using hp 0
  by_cases hn : n = 0
  · subst n
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun x _ => (hf x).hasDerivAt) (hd.intervalIntegrable 0 1)
    rw [fourierCoeffOn_eq_integral]
    simp [hi, he]
  · have h := fourierCoeffOn_of_hasDerivAt (show (0 : ℝ) < 1 from zero_lt_one)
      hn (fun x _ => (hf x).hasDerivAt) (hd.intervalIntegrable 0 1)
    rw [he, sub_self, mul_zero, Complex.ofReal_one, Complex.ofReal_zero, sub_zero,
      one_mul, zero_sub, div_mul_eq_mul_div, one_mul] at h
    have hz : (-2 * (Real.pi : ℂ) * Complex.I * n) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (by exact_mod_cast hn)
    have ht := (eq_div_iff hz).mp h
    linear_combination ht

theorem fourierCoeffOn_iteratedDeriv {f : ℝ → ℂ} {q : ℕ} (hf : ContDiff ℝ q f)
    (hp : Function.Periodic f 1) (n : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) (iteratedDeriv q f) n =
      (2 * (Real.pi : ℂ) * Complex.I * n) ^ q * fourierCoeffOn zero_lt_one f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hd := hf.continuous_iteratedDeriv (q + 1) le_rfl
    rw [iteratedDeriv_succ] at hd ⊢
    rw [fourierCoeffOn_deriv_unit (hf.differentiable_iteratedDeriv q
      (Nat.cast_lt.mpr q.lt_succ_self)) hd (periodic_iteratedDeriv_unit hp q),
      ih (hf.of_le (Nat.cast_le.mpr q.le_succ)), pow_succ']
    ring

theorem norm_fourierCoeffOn_unit_le {f : ℝ → ℂ} {M : ℝ} (n : ℤ)
    (h : ∀ x, ‖f x‖ ≤ M) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
  intro x _
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  exact h x

theorem norm_fourierCoeffOn_le_div_pow {f : ℝ → ℂ} {q : ℕ} {B C : ℝ} {n : ℤ}
    (hf : ContDiff ℝ q f) (hp : Function.Periodic f 1) (hn : n ≠ 0)
    (hbound : ∀ x : ℝ, ‖iteratedDeriv q f x‖ ≤ B * C ^ q) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) f n‖ ≤
      B * (C / (n.natAbs : ℝ)) ^ q := by
  have h := norm_fourierCoeffOn_unit_le n hbound
  rw [fourierCoeffOn_iteratedDeriv hf hp, norm_mul, norm_pow] at h
  have hn' : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hfreq : (n.natAbs : ℝ) ≤ ‖(2 * (Real.pi : ℂ) * Complex.I * n : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [Complex.norm_two]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn' q), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hfreq q)
    (norm_nonneg _)).trans h

end Q484.FourierCut
