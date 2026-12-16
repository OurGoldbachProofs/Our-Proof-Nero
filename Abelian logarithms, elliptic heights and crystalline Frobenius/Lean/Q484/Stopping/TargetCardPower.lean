import Mathlib

namespace Q484.Stopping

theorem target_card_power {x : ℝ} {k d s t : ℕ} (hk : 2 ≤ k) (hx : 10 ≤ x)
    (hkx : (k:ℝ) ≤ x) (hd : 2*(d:ℝ)+1 ≤ x) (hs : s ≤ (⌈x^3⌉₊*d + 1)^k)
    (ht : t ≤ s+⌈x^3⌉₊^k) :
    ((k*s+2*t+(k*⌈x^3⌉₊)*k*d+(k*⌈x^3⌉₊)*2*d:ℕ):ℝ) ≤ x^(7*k) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hx3 : 1 ≤ x^3 := one_le_pow₀ hx1
  have hc : (⌈x^3⌉₊:ℝ) ≤ 2*x^3 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x^3 by positivity)]
  have hc4 : (⌈x^3⌉₊:ℝ) ≤ x^4 := by
    rw [pow_succ' x 3]
    exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hcd : (⌈x^3⌉₊:ℝ)*d + 1 ≤ x^4 := by
    linarith only [hx3, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ x^3 by positivity)]
  have hs' : (s:ℝ) ≤ x^(4*k) := by
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hcd k)
    exact_mod_cast hs
  have ht' : (t:ℝ) ≤ 2*x^(4*k) := by
    have h : (t:ℝ) ≤ (s:ℝ) + (⌈x^3⌉₊:ℝ)^k := by exact_mod_cast ht
    rw [two_mul]
    refine h.trans (add_le_add hs' ?_)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc4 k
  have hterm (u : ℝ) (hu : 0 ≤ u) (hux : u ≤ x) :
      (k:ℝ)*⌈x^3⌉₊*u*d ≤ x^(4*k) := by
    calc
      _ = (k:ℝ)*u*((⌈x^3⌉₊:ℝ)*d) := by ring
      _ ≤ x*x*x^4 := mul_le_mul (mul_le_mul hkx hux hu hx0)
        (by linarith only [hcd]) (by positivity) (by positivity)
      _ = x^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)
  push_cast
  calc
    _ ≤ 10*x^(4*k+1) := by
      rw [pow_succ x (4*k)]
      linarith only [mul_le_mul hkx hs' (Nat.cast_nonneg s) hx0, ht',
        hterm k (Nat.cast_nonneg _) hkx, hterm 2 (by norm_num) (by linarith),
        mul_le_mul_of_nonneg_right hx (show 0 ≤ x^(4*k) by positivity),
        show 0 ≤ x^(4*k) by positivity]
    _ ≤ x*x^(4*k+1) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x^(4*k+1+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)

end Q484.Stopping
