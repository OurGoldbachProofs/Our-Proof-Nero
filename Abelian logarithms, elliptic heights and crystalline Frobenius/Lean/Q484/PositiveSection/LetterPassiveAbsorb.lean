import Q484.Scales.ULimit
import Q484.Scales.LogScale

namespace Q484.PositiveSection
open Filter Q484.Scales

theorem letterPassiveAbsorb (k d₀ : ℕ) (hd : k + 75 ≤ d₀) :
    ∀ᶠ m : ℕ in atTop,
      let R := smoothR m
      let z := (2 : ℝ)^((m : ℝ)*R^(k+70 : ℕ))
      ∀ x : ℝ, 0 ≤ x → x ≤ (2 : ℝ)^(auxU k m / 2) →
        max z (x*((x*(z*z))*z))+1 ≤ (2 : ℝ)^((m : ℝ)*R^(d₀-1 : ℕ)) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 6),
    U_pos k, (U_log k).def (show (0 : ℝ) < 1 by norm_num)] with m hm hr hu hl
  intro R z x hx hx'
  change 6 ≤ R at hr
  have hR : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (1 : ℝ) ≤ auxU k m := by exact_mod_cast (show 1 ≤ auxU k m from hu)
  have hU : (auxU k m : ℝ) ≤ R := by
    apply (Real.log_le_log_iff (zero_lt_one.trans_le hu') hp).mp
    change ‖Real.log (auxU k m : ℝ)‖ ≤ 1 * ‖Real.log R‖ at hl
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu'),
      abs_of_nonneg (Real.log_nonneg hR), one_mul] at hl
  let w := (m : ℝ)*R^(k+70 : ℕ)
  have hw : R ≤ w := by
    have h : R ≤ R^(k+70 : ℕ) := by
      simpa using pow_le_pow_right₀ hR (show 1 ≤ k + 70 by omega)
    exact h.trans (le_mul_of_one_le_left (by positivity) hm')
  have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (hp.le.trans hw)
  have hxz : x ≤ z := by
    refine hx'.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans (hU.trans hw))
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hmax : max z (x*((x*(z*z))*z)) ≤ z^5 := by
    refine max_le (by simpa using pow_le_pow_right₀ hz (show 1 ≤ 5 by decide)) ?_
    calc
      _ ≤ z*((z*(z*z))*z) := by gcongr
      _ = z^5 := by ring
  have hw' : w*5 + 1 ≤ (m : ℝ)*R^(d₀-1 : ℕ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (show k+70+1 ≤ d₀-1 by omega)) (Nat.cast_nonneg m))
    rw [pow_succ, ← mul_assoc]
    change w*5 + 1 ≤ w*R
    linarith [mul_le_mul_of_nonneg_left hr (hp.le.trans hw)]
  calc
    _ ≤ z^5 + z^5 := add_le_add hmax (one_le_pow₀ hz)
    _ = (2 : ℝ)^(w*5 + 1) := by
      change ((2 : ℝ)^w)^5 + ((2 : ℝ)^w)^5 = _
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hw'

end Q484.PositiveSection
