import Q484.Signed.CMMarkMixedDeriv
import Q484.Signed.CMMarkMixedTaylor

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F]

theorem cm_mark_mixed_translate (b : ℕ → F) (w : F) (k i j : ℕ) :
    cmMarkMixedTaylor (cmMarkMixed b) w k i j =
      ((i+k).choose i : F) * coeff (i+k) (coeff j (cmMarkHSeries (bSeries b))) * w^i := by
  have he : (((i+k).choose i : F) * i.factorial * k.factorial) = (i+k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i k)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hC : (j.factorial : PowerSeries F) = PowerSeries.C (j.factorial : F) :=
    (map_natCast PowerSeries.C _).symm
  have fi : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have fj : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have fk : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [cmMarkMixedTaylor, ← cm_mark_mixed_deriv b (i+k) j, cmMarkHDeriv, hC, coeff_C_mul, ← he]
  field_simp
  <;> ring

end Q484.Signed
