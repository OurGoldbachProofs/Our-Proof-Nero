import Q484.Signed.CMMarkHExpRing
import Q484.HeightGrid.HJet
import Q484.HeightGrid.HExp

namespace Q484.Signed
open PowerSeries Q484.HeightGrid

variable {F : Type*} [NormedField F] [CharZero F]

theorem cmMarkHKernel_specialize (x b : ℕ → F) (db : ∀ i, b (i+1) = x i) :
    cmMarkHKernel b = hJetKernel x (b 0) := by
  ext n
  rw [cmMarkHKernel, hJetKernel, coeff_mk, coeff_mk]
  match n with
  | 0 => rfl
  | 1 => simp
  | i+2 =>
    change -b (i+1) * algebraMap ℚ F (1 / ((i+2).factorial : ℚ)) =
      -(x i / ((i+2).factorial : F))
    rw [db, map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv, neg_mul]

theorem cmMarkHSeries_specialize (x b : ℕ → F) (db : ∀ i, b (i+1) = x i) :
    cmMarkHSeries b = hExpSeries (hJetKernel x (b 0)) := by
  rw [cmMarkHSeries, cmMarkHKernel_specialize x b db, hExpSeries]

end Q484.Signed
