import Mathlib
open AddCircle Complex Real
namespace Leb

theorem sin_fourier_coeff (k : ℤ) :
    fourierCoeffOn Real.pi_pos (fun x : ℝ => (Real.sin x : ℂ)) k =
      -2 / ((Real.pi : ℂ) * ((2*(k:ℂ))^2-1)) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hk : k = 0
  · subst k
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, Complex.real_smul]
    rw [intervalIntegral.integral_ofReal, integral_sin]
    simp [Real.cos_pi]
    field_simp
    <;> ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd : (2*(k:ℂ))^2-1 ≠ 0 := by
    have h : (2*k)^2-1 ≠ 0 := by
      rw [sq]
      nlinarith [show 1 ≤ k*k by rcases lt_or_gt_of_ne hk with hl|hl <;> nlinarith]
    exact_mod_cast h
  have hs := fourierCoeffOn_of_hasDerivAt Real.pi_pos
    (f := fun x : ℝ => (Real.sin x : ℂ)) (f' := fun x => (Real.cos x : ℂ)) hk
    (fun x _ => (Real.hasDerivAt_sin x).ofReal_comp)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hc := fourierCoeffOn_of_hasDerivAt Real.pi_pos
    (f := fun x : ℝ => (Real.cos x : ℂ)) (f' := (-1 : ℂ) • (fun x => (Real.sin x : ℂ))) hk
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).ofReal_comp)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [fourierCoeffOn.const_smul] at hc
  simp only [Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, ofReal_neg,
    ofReal_one, ofReal_zero, sub_zero, AddCircle.coe_zero, fourier_eval_zero, smul_eq_mul] at hs hc
  rw [eq_div_iff (mul_ne_zero hp hd)]
  field_simp at hs hc
  linear_combination -2 * I * k * hs - hc +
    4 * π * (k:ℂ)^2 * fourierCoeffOn Real.pi_pos (fun x : ℝ => (Real.sin x : ℂ)) k * Complex.I_sq
#print axioms sin_fourier_coeff
end Leb
