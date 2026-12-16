import Q484.Local.BallPlaces
import Q484.Readout.DiscCover

namespace Q484.Division
open NumberField Module Q484.Local Q484.Readout

theorem disc_budget {F : Type} [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hI : I ≠ 0)
    (d : ℕ) (hd : 0 < d) (J : Ideal (𝓞 F))
    (hn : (Ideal.absNorm J : ℝ) = (d : ℝ) ^ finrank ℚ F * (FractionalIdeal.absNorm I : ℝ))
    (a : ℝ) (ha : discCost I ≤ a) :
    ballThreshold F ≤ Real.log d + Real.log 2 * a +
      (-Real.log (Ideal.absNorm J : ℝ)) / (finrank ℚ F : ℝ) := by
  have hp : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast mt FractionalIdeal.absNorm_eq_zero_iff.mp hI
  have hdeg : (finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans (b := Real.log d + Real.log 2 * discCost I + (-Real.log (Ideal.absNorm J : ℝ)) / (finrank ℚ F : ℝ)) ?_ (by gcongr)
  exact le_of_eq (by
    rw [(div_eq_iff hl.ne').mp (ballThreshold_binary F), hn,
      Real.log_mul (by positivity) hp, Real.log_pow]
    unfold discCost Real.logb
    field_simp
    <;> ring)

end Q484.Division
