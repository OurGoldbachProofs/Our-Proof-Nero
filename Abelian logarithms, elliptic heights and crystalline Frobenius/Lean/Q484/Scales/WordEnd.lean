import Mathlib

namespace Q484.Scales

private theorem word_double {a b t : ℝ} (ha : a ≤ (2:ℝ)^t) (hb : b ≤ (2:ℝ)^t) :
    a + b ≤ (2:ℝ)^(t+1) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith only [ha,hb]

theorem word_end {x z R core shift bound : ℝ} {m dim n : ℕ}
    (hm : 10 ≤ m) (hx : 4 ≤ x) (hxs : x ≤ (m:ℝ)^2)
    (hr : 0 ≤ R) (hr' : R ≤ (2:ℝ)^(12*x))
    (hc : core ≤ (2:ℝ)^((m:ℝ)^4)) (hs : 0 ≤ shift)
    (hs' : shift ≤ (2:ℝ)^(-2*z)) (hb : 0 ≤ bound)
    (hb' : bound ≤ (2:ℝ)^((m:ℝ)^10)) (hd : (dim:ℝ) ≤ 2^x)
    (hn : ((n+1:ℕ):ℝ) ≤ 2^x) (hz : 40*x*((n+1:ℕ):ℝ) ≤ z) :
    ((dim:ℝ)*bound+1)^2*R+core ≤ (2:ℝ)^((m:ℝ)^11) ∧
    (dim:ℝ)*R*((dim:ℝ)^n*((n+1:ℕ):ℝ)*R^n)*shift ≤ (2:ℝ)^(-z) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have ho : (1:ℝ) ≤ 2 := by norm_num
  have hm' : 10 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx' : 0 ≤ x := by linarith
  constructor
  · have h4 : (m:ℝ)^4 ≤ (m:ℝ)^10 :=
      pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ m) (by decide)
    have hbig : 100*x ≤ (m:ℝ)^10 := by
      have h2 : 100 ≤ (m:ℝ)^2 := by nlinarith
      nlinarith only [hxs,h4,mul_le_mul_of_nonneg_right h2 (sq_nonneg (m:ℝ))]
    have h11 : 10*(m:ℝ)^10 ≤ (m:ℝ)^11 := by
      rw [pow_succ (m:ℝ) 10, mul_comm]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
    have hprod : (dim:ℝ)*bound ≤ (2:ℝ)^(x+(m:ℝ)^10) := by
      rw [Real.rpow_add hp]
      exact mul_le_mul hd hb' hb (by positivity)
    have hsum := word_double hprod (Real.one_le_rpow ho
      (show 0 ≤ x+(m:ℝ)^10 by positivity))
    have hsq : ((dim:ℝ)*bound+1)^2*R ≤ (2:ℝ)^((x+(m:ℝ)^10+1)*↑(2:ℕ)+12*x) := by
      rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hsum 2) hr' hr (by positivity)
    have hcore := hc.trans (Real.rpow_le_rpow_of_exponent_le ho
      (show (m:ℝ)^4 ≤ (x+(m:ℝ)^10+1)*↑(2:ℕ)+12*x by
        norm_num
        linarith only [h4,hbig,hx]))
    apply (word_double hsq hcore).trans
    apply Real.rpow_le_rpow_of_exponent_le ho
    norm_num
    linarith only [h11,hbig,hx]
  · calc
      _ ≤ (2:ℝ)^x * 2^(12*x) * (((2:ℝ)^x)^n * 2^x * ((2:ℝ)^(12*x))^n) *
          2^(-2*z) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
        simp only [← Real.rpow_add hp]
        apply Real.rpow_le_rpow_of_exponent_le ho
        push_cast at hz
        linarith only [hz,hx,mul_nonneg hx' (Nat.cast_nonneg (α := ℝ) n)]

end Q484.Scales
