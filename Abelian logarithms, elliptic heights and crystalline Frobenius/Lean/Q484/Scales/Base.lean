import Mathlib

namespace Q484.Scales
open Filter

def step (b j : ℕ) := (400*b)^j
def cap (b d : ℕ) := 8*b*step b d + 1
def level (b d r : ℕ) := 2^(r^cap b d)
def window (b r j : ℕ) := r^(4*b*step b j)
def count (b r j : ℕ) := r^step b j
def cutoff (b r j : ℕ) := (2:ℤ)^((window b r j)^2)
def degree (b r j : ℕ) := (window b r j)^(count b r j)

theorem step_pos {b : ℕ} (hb : 0 < b) (j : ℕ) : 0 < step b j := by
  unfold step
  positivity

theorem cap_gt {b d j : ℕ} (hb : 0 < b) (hj : j ≤ d) :
    8*b*step b j < cap b d := by
  apply Nat.lt_succ_of_le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)

theorem level_top (b d : ℕ) : Tendsto (level b d) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h : r ≤ r^cap b d := by
    simpa using Nat.pow_le_pow_right hr (show 1 ≤ cap b d by unfold cap; omega)
  exact h.trans (Nat.lt_two_pow_self (n := r^cap b d)).le

theorem cutoff_le {b d r j : ℕ} (hb : 0 < b) (hr : 1 ≤ r) (hj : j ≤ d) :
    cutoff b r j ≤ (2:ℤ)^level b d r := by
  apply pow_le_pow_right₀ (by norm_num)
  unfold window level
  rw [← pow_mul, show 4*b*step b j*2 = 8*b*step b j by ring]
  exact (Nat.pow_le_pow_right hr (cap_gt hb hj).le).trans
    (Nat.lt_two_pow_self (n := r^cap b d)).le

theorem window_top {b : ℕ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun r => window b r j) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hk := step_pos hb j
  simpa [window] using Nat.pow_le_pow_right hr (show 1 ≤ 4*b*step b j by
    exact Nat.mul_pos (by omega) hk)

theorem degree_top {b : ℕ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun r => degree b r j) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (window_top hb j)
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h : 1 ≤ window b r j := one_le_pow₀ hr
  simpa [degree] using Nat.pow_le_pow_right h (show 1 ≤ count b r j from one_le_pow₀ hr)

theorem prev_window {b r : ℕ} (hb : 0 < b) (hr : 1 ≤ r) (j : ℕ) :
    r * window b r j ^ 2 ≤ count b r (j+1) := by
  unfold window count step
  rw [← pow_mul, ← pow_succ', pow_succ (400*b)]
  apply Nat.pow_le_pow_right hr
  have h : 0 < (400*b)^j := by positivity
  nlinarith [Nat.mul_pos hb h]

end Q484.Scales
