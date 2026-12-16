import Mathlib

namespace Q484.JointCrystal
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {a₄ a₆ X Y : K}

theorem curveBoxShiftError (ha : ‖a₄‖ ≤ 1) (hb : ‖a₆‖ ≤ 1)
    (big : 1 < ‖X‖) (eq : Y^2 = X^3+a₄*X+a₆) :
    ‖(Y/X)^2-X‖ ≤ 1 := by
  have hp := zero_lt_one.trans big
  have hn := norm_pos_iff.mp hp
  have he : (Y/X)^2-X = (a₄*X+a₆)/X^2 := by
    rw [div_pow,eq]
    field_simp
    ring
  rw [he,norm_div,norm_pow,div_le_iff₀ (pow_pos hp 2),one_mul]
  refine (norm_add_le_max _ _).trans (max_le ?_ (hb.trans (one_le_pow₀ big.le)))
  rw [norm_mul,pow_two]
  exact mul_le_mul_of_nonneg_right (ha.trans big.le) hp.le

theorem curveBoxShiftY (ha : ‖a₄‖ ≤ 1) (hb : ‖a₆‖ ≤ 1)
    (hx : ‖X‖ ≤ 1) (eq : Y^2 = X^3+a₄*X+a₆) :
    ‖Y‖ ≤ 1 := by
  have sq : ‖Y‖^2 ≤ 1 := by
    rw [← norm_pow,eq]
    refine (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans
      (max_le ?_ ?_)) hb)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hx
  nlinarith

end Q484.JointCrystal

