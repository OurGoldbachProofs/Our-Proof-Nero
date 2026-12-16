import Q484.JointCrystal.CurveBoxShiftEvaluate

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid

theorem shiftFactorBound {K V : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] (D : CurveBoxShort K V) (x y m : K)
    (hx : ‖x‖ ≤ D.B) (hy : ‖y‖ ≤ D.B) (n : ℕ) :
    ‖coeff n (D.shiftFactor x y m)‖ ≤ max 1 ‖m‖ * D.B^n := by
  have hs := (hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY).1 n
  have ha := (curveBoxHUnit x y D.hx D.hy D.hB D.h₂ D.hX D.hY hx hy).2.2.2.1 n
  rw [shiftFactor,map_neg,norm_neg,map_add]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ (ha.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans D.hB) n)
    (le_max_left _ _)))
  rw [mul_comm _ (C m),coeff_C_mul,norm_mul]
  exact mul_le_mul (le_max_right _ _) hs (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))

end Q484.JointCrystal.CurveBoxShort
