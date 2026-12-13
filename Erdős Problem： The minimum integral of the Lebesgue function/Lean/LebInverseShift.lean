import Mathlib
noncomputable section
namespace Leb
open Complex
def zsin (z : ℂ) := Complex.sin z ^ 2
def zreg (h : ℝ) (z : ℂ) := zsin z / Complex.sqrt (zsin z + 100*(h:ℂ)^2)
theorem zsin_diff (z : ℂ) : DifferentiableAt ℂ zsin z := differentiableAt_sin.pow 2
variable {h : ℝ} {z : ℂ}

private theorem phase (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    ‖exp (z*I) - exp (↑z.re*I)‖ ≤ 2*h := by
  have e : z*I = ↑z.re*I + ↑(-z.im) := by apply Complex.ext <;> simp
  rw [e,exp_add,← mul_sub_one,norm_mul,norm_exp_ofReal_mul_I,one_mul]
  have l : ‖(↑(-z.im) : ℂ)‖ ≤ h := by simpa using hz
  exact (norm_exp_sub_one_le (l.trans (by linarith))).trans (by linarith)

private theorem sine_error (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    ‖Complex.sin z - ↑(Real.sin z.re)‖ ≤ 2*h := by
  have p := phase hs (z := -z) (by simpa using hz)
  simp only [neg_re, ofReal_neg] at p
  have q := phase hs hz
  rw [ofReal_sin,Complex.sin,Complex.sin,← sub_div,← sub_mul,norm_div,norm_mul,norm_I,mul_one]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [show exp (-z * I) - exp (z * I) - (exp (-↑z.re * I) - exp (↑z.re * I)) =
    (exp (-z * I) - exp (-↑z.re * I)) - (exp (z * I) - exp (↑z.re * I)) by ring]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_sub_le _ _).trans (by linarith))

private theorem square_error (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    ‖zsin z - ↑(|Real.sin z.re|^2)‖ ≤ 4*h*|Real.sin z.re| + 4*h^2 := by
  have e := sine_error hs hz
  have hp := (abs_nonneg _).trans hz
  have f := norm_sub_norm_le (Complex.sin z) (↑(Real.sin z.re))
  rw [Complex.norm_real, Real.norm_eq_abs] at f
  rw [zsin,sq_abs,ofReal_pow,sq_sub_sq, norm_mul]
  have t := norm_add_le (Complex.sin z) (↑(Real.sin z.re))
  rw [Complex.norm_real,Real.norm_eq_abs] at t
  nlinarith [mul_le_mul e (show ‖Complex.sin z + ↑(Real.sin z.re)‖ ≤ 2*|Real.sin z.re|+2*h by linarith) (norm_nonneg _) (by positivity)]

theorem zsin_bound (hp : 0 < h) (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    ‖zsin z - ↑(|Real.sin z.re|^2)‖ ≤ 10*h :=
  (square_error hs hz).trans (by nlinarith [Real.abs_sin_le_one z.re])

open scoped ComplexOrder in
theorem zreg_real (h x : ℝ) : zreg h (x : ℂ) = ↑((|Real.sin x|^2) / Real.sqrt (|Real.sin x|^2+100*h^2)) := by
  have t : 0 ≤ Real.sin x ^ 2 + 100*h^2 := by positivity
  have e := Complex.sqrt_of_nonneg (a := ((Real.sin x ^ 2 + 100*h^2 : ℝ) : ℂ)) (by rw [Complex.nonneg_iff]; exact ⟨t,rfl⟩)
  rw [zreg,zsin,sq_abs,ofReal_div,← ofReal_sin,← ofReal_pow]
  rw [ofReal_re] at e
  rw [← e, ofReal_add, ofReal_mul, ofReal_pow h]
  norm_num
private theorem lower (hp : 0 < h) (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    (|Real.sin z.re|/2 + h)^2 ≤ (zsin z + 100*(h:ℂ)^2).re := by
  have r := (re_le_norm (↑(|Real.sin z.re|^2) - zsin z))
  rw [sub_re, ofReal_re, norm_sub_rev] at r
  have e := r.trans (square_error hs hz)
  rw [show (100:ℂ)*(h:ℂ)^2 = ((100*h^2 : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]
  nlinarith [sq_nonneg (|Real.sin z.re| - 5*h)]

private theorem root_aux {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt w ^ 2 = w ∧ 0 ≤ (Complex.sqrt w).re := by
  have ne : w ≠ 0 := by intro e; simp [e] at hw
  constructor
  · rw [sqrt_eq_exp ne, sq, ← exp_add, add_halves, Complex.exp_log ne]
  · rw [Complex.sqrt,cpow_inv_two_re]
    positivity

private theorem root_close {w : ℂ} {a : ℝ} (ha : 0 ≤ a) (hp : 0 < h)
    (hl : (a/2+h)^2 ≤ w.re)
    (he : ‖w-↑(a^2)‖ ≤ 4*h*a+104*h^2) :
    h ≤ ‖Complex.sqrt w‖ ∧ ‖Complex.sqrt w - ↑a‖ ≤ 104*h := by
  have hw : 0 < w.re := lt_of_lt_of_le (by positivity) hl
  obtain ⟨sqw, pos⟩ := root_aux hw
  have lo := hl.trans (re_le_norm _)
  rw [← sqw,norm_pow] at lo
  have bound : a/2+h ≤ ‖Complex.sqrt w‖ := by nlinarith [norm_nonneg (Complex.sqrt w)]
  have hi : ‖Complex.sqrt w‖ ≤ ‖Complex.sqrt w + ↑a‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero]
    nlinarith
  have e : ‖Complex.sqrt w - ↑a‖ * ‖Complex.sqrt w + ↑a‖ ≤ 4*h*a+104*h^2 := by
    rw [← norm_mul,mul_comm,← sq_sub_sq,sqw,← ofReal_pow]
    exact he
  refine ⟨by linarith,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < ‖Complex.sqrt w + ↑a‖ by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (bound.trans hi) hp.le]

private theorem root_bounds (hp : 0 < h) (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    h ≤ ‖Complex.sqrt (zsin z + 100*(h:ℂ)^2)‖ ∧
    ‖Complex.sqrt (zsin z + 100*(h:ℂ)^2) - ↑|Real.sin z.re|‖ ≤ 104*h := by
  apply root_close (abs_nonneg _) hp (lower hp hs hz)
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [show ‖(100:ℂ)‖ = 100 by norm_num]
  linarith [square_error hs hz]

set_option maxHeartbeats 600000 in
theorem zreg_diff (hp : 0 < h) (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    DifferentiableAt ℂ (zreg h) z := by
  have hw := lt_of_lt_of_le (show 0 < (|Real.sin z.re|/2+h)^2 by positivity) (lower hp hs hz)
  have d : DifferentiableAt ℂ (fun t => zsin t + 100*(h:ℂ)^2) z :=
    (zsin_diff z).add_const _
  have q := (differentiableAt_sqrt (mem_slitPlane_iff.mpr (Or.inl hw))).comp z d
  have e := norm_pos_iff.mp (lt_of_lt_of_le hp (root_bounds hp hs hz).1)
  exact (zsin_diff z).div q e

theorem zreg_bound (hp : 0 < h) (hs : h ≤ 1/10) (hz : |z.im| ≤ h) :
    ‖zreg h z - ↑|Real.sin z.re|‖ ≤ 300*h := by
  let w := Complex.sqrt (zsin z + 100*(h:ℂ)^2)
  obtain ⟨hb,hc⟩ := root_bounds hp hs hz
  have hw : h ≤ ‖w‖ := hb
  have hn := hp.trans_le hw
  have sqw : w^2 = zsin z + 100*(h:ℂ)^2 :=
    (root_aux (lt_of_lt_of_le (by positivity) (lower hp hs hz))).1
  have e : zreg h z - w = -(100*(h:ℂ)^2)/w := by
    change zsin z / w - w = _
    field_simp [norm_pos_iff.mp hn]
    linear_combination -sqw
  have b : ‖zreg h z - w‖ ≤ 100*h := by
    rw [e,norm_div,norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (div_le_iff₀ hn).mpr
    norm_num
    nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
  change ‖w - ↑|Real.sin z.re|‖ ≤ 104*h at hc
  linarith
#print axioms zreg_bound
end Leb
