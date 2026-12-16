import Mathlib

namespace Q484.JointCrystal
open IsUltrametricDist
set_option maxHeartbeats 1400000

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem curveBoxShiftBound {x y X u m b c : K}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (big : 1 < ‖X‖) (err : ‖u^2-X‖ ≤ 1) (hc : ‖c-u‖ ≤ 1)
    (slope : m*(X-x) = u*X-y) :
    ‖m-u‖*‖u‖ ≤ 1 ∧ ‖m^2-x-X‖ ≤ 1 ∧ ‖b+c-m‖ ≤ 1 := by
  have sub (a d : K) : ‖a-d‖ ≤ max ‖a‖ ‖d‖ := by
    simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max a (-d)
  have sq : ‖u‖^2 = ‖X‖ := by
    have he := norm_add_eq_max_of_norm_ne_norm (err.trans_lt big).ne
    rw [sub_add_cancel,max_eq_right (err.trans big.le),norm_pow] at he
    exact he
  have large : 1 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
  have den : ‖X-x‖ = ‖X‖ := by
    rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact (hx.trans_lt big).ne'),
      norm_neg,max_eq_left (hx.trans big.le)]
  have h : ‖m-u‖*‖u‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le large)
    rw [mul_assoc]
    have e : (m-u)*(X-x) = u*x-y := by linear_combination slope
    rw [← pow_two,sq,← den,← norm_mul,e,one_mul]
    refine (sub _ _).trans (max_le ?_ (hy.trans large))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  have small := (le_mul_of_one_le_right (norm_nonneg (m-u)) large).trans h
  have hm : ‖m‖ ≤ ‖u‖ := by
    simpa only [sub_add_cancel] using (norm_add_le_max (m-u) u).trans
      (max_le (small.trans large) le_rfl)
  have diff : ‖m^2-u^2‖ ≤ 1 := by
    rw [sq_sub_sq,mul_comm,norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le_max m u).trans (max_le hm le_rfl))
      (norm_nonneg (m-u))).trans h
  refine ⟨h,?_,?_⟩
  · rw [show m^2-x-X = (m^2-u^2)+(u^2-X)-x by ring]
    exact (sub _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le diff err)) hx)
  · rw [show b+c-m = b+(c-u)-(m-u) by ring]
    exact (sub _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le hb hc)) small)

end Q484.JointCrystal
