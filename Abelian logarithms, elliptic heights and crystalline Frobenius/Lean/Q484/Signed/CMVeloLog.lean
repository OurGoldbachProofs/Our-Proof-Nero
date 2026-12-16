import Mathlib

namespace Q484.Signed

theorem cm_velo_log {K : Type*} [Field K] [CharZero K]
    (log : K → K) (hm : ∀ a b : K, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b)
    {d d' n : ℕ} {R : ℚ} {D S : K}
    (hr : (d' : ℚ)^2 = |R| * (d : ℚ)^(2*n))
    (hd : D^2 = (R : K) * (d : K)^(2*n)) :
    2 * log (D/S) = 2 * log ((d' : K)/S) := by
  have hs : ((d' : ℚ)^2)^2 = (R * (d : ℚ)^(2*n))^2 := by
    rw [hr,mul_pow,sq_abs,mul_pow]
  have he : ((d' : K)^2)^2 = ((R : K) * (d : K)^(2*n))^2 := by
    simpa only [Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast] using congrArg (fun x : ℚ => (x : K)) hs
  have hq : ((D/S)^2)^2 = (((d' : K)/S)^2)^2 := by
    rw [div_pow,div_pow,div_pow,div_pow,hd,he]
  suffices h : ∀ a b : K, (a^2)^2 = (b^2)^2 → 2 * log a = 2 * log b from h _ _ hq
  intro a b e
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow (by decide : (2 : ℕ) ≠ 0)] at e
    rw [ha,eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero e.symm)]
  have hb : b ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow (by decide : (2 : ℕ) ≠ 0)] at e
    exact ha (eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero e))
  have sqlog (x : K) (hx : x ≠ 0) : log (x^2) = 2 * log x := by
    rw [pow_two,hm x x hx hx,two_mul]
  have h := congrArg log e
  rw [sqlog _ (pow_ne_zero 2 ha),sqlog _ (pow_ne_zero 2 hb),sqlog _ ha,sqlog _ hb] at h
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h

end Q484.Signed

