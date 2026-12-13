import Mathlib
namespace Leb
open Complex
theorem zlower {a e : ℝ} {z : ℂ} (ha : 0 < a) (he : e ≤ 1/2)
    (hz : ‖z - ↑a‖ ≤ e*a) : a/2 ≤ ‖z‖ := by
  have h := norm_sub_norm_le (a : ℂ) z
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h
  nlinarith

theorem zmul_err {b c e : ℝ} {B C : ℂ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hsmall : e ≤ 1)
    (hB : ‖B - ↑b‖ ≤ e*b) (hC : ‖C - ↑c‖ ≤ e*c) :
    ‖B*C - ↑(b*c)‖ ≤ 3*e*(b*c) := by
  have cb : ‖C‖ ≤ 2*c := by
    have h := norm_sub_norm_le C (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at h
    nlinarith
  rw [show B*C - ↑(b*c) = (B-b)*C + ↑b*(C-c) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  calc
    _ ≤ e*b*(2*c) + b*(e*c) := add_le_add
      (mul_le_mul hB cb (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hC hb)
    _ = _ := by ring

theorem zdiv_err {a b c e : ℝ} {A B C : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (he : 0 ≤ e) (hsmall : e ≤ 1/2)
    (hA : ‖A - ↑a‖ ≤ 100*e*a) (hB : ‖B - ↑b‖ ≤ e*b) (hC : ‖C - ↑c‖ ≤ e*c) :
    ‖A/(2*B*C) - ↑(a/(2*b*c))‖ ≤ 412*e*(a/(2*b*c)) := by
  let k := a/(2*b*c)
  have hk : 0 < k := by unfold k; positivity
  have eq : a = k*(2*b*c) := (div_mul_cancel₀ a (show 2*b*c ≠ 0 by positivity)).symm
  have lb := zlower hb hsmall hB
  have lc := zlower hc hsmall hC
  have low : b*c/2 ≤ ‖2*B*C‖ := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    nlinarith [mul_le_mul lb lc (by positivity) (norm_nonneg _)]
  have pos : 0 < ‖2*B*C‖ := lt_of_lt_of_le (by positivity) low
  have mul := zmul_err hb.le hc.le he (by linarith) hB hC
  change ‖A/(2*B*C) - ↑k‖ ≤ 412*e*k
  rw [div_sub' (norm_pos_iff.mp pos), norm_div]
  apply (div_le_iff₀ pos).2
  have eqa : (a : ℂ) = (k : ℂ)*(2*b*c) := by exact_mod_cast eq
  rw [show A - (2*B*C)*↑k = (A-a) - (2*(k:ℂ))*(B*C - ↑(b*c)) by
    push_cast; rw [eqa]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  refine (add_le_add hA (mul_le_mul_of_nonneg_left mul (by positivity : 0 ≤ 2*k))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 412*e*k))
  rw [eq]
  exact le_of_eq (by ring)
#print axioms zdiv_err
end Leb
