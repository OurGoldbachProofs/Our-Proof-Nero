import Mathlib

namespace Q484.PositiveSection

theorem letterTensorRankBudget {R : ℝ} {t d q a u c : ℕ}
    (hR : 1 ≤ R) (ht : t ≤ ⌈R⌉₊^2) (hd : 1 ≤ d)
    (ha : (a:ℝ)*R^31 ≤ (d:ℝ)*(2*(c:ℝ)))
    (hu : u ≤ q*(t*a*d^(t-1))) :
    (u:ℝ)*R^29 ≤ ((q*d^t : ℕ):ℝ)*(8*(c:ℝ)) := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  cases t with
  | zero =>
    simp at hu
    rw [hu]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  | succ n =>
    have hc : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr]
    have ht' : ((n+1 : ℕ):ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by exact_mod_cast ht
    have hb : ((n+1 : ℕ):ℝ) ≤ 4*R^2 := by
      exact (ht'.trans (pow_le_pow_left₀ (by positivity) hc _)).trans_eq (by ring)
    have hu' : (u:ℝ) ≤ (q:ℝ)*(((n+1 : ℕ):ℝ)*a*(d:ℝ)^n) := by
      exact_mod_cast hu
    calc
      _ ≤ (q:ℝ)*(((n+1 : ℕ):ℝ)*a*(d:ℝ)^n)*R^29 :=
        mul_le_mul_of_nonneg_right hu' (by positivity)
      _ ≤ (q:ℝ)*(4*R^2*a*(d:ℝ)^n)*R^29 := by gcongr
      _ = 4*(q:ℝ)*(d:ℝ)^n*((a:ℝ)*R^31) := by ring
      _ ≤ 4*(q:ℝ)*(d:ℝ)^n*((d:ℝ)*(2*(c:ℝ))) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, pow_succ]; ring

end Q484.PositiveSection
