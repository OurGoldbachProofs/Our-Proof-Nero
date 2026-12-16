import Q484.Scales.Limits

namespace Q484.Scales
open Filter Asymptotics

def prevBits (b r j : ℕ) := count b r j / r

theorem previous_cutoff {b r j i : ℕ} (hb : 0 < b) (hr : 1 ≤ r) (hi : i < j) :
    cutoff b r i ≤ ((2^prevBits b r j:ℕ):ℤ) := by
  unfold cutoff
  push_cast
  apply pow_le_pow_right₀ (by norm_num)
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [mul_comm]
  exact (prev_window hb hr i).trans (Nat.pow_le_pow_right hr
    (Nat.pow_le_pow_right (show 1 ≤ 400*b by omega) hi))

theorem height_bound {b r j d u v : ℕ} (hb : 0 < b)
    (hr : d.factorial*d+d+1 ≤ r) (hu : u+v=d) :
    u.factorial * (2^prevBits b r j)^u * v ≤ 2^count b r j := by
  have hr1 : 1 ≤ r := by omega
  have h1 : 1 ≤ prevBits b r j := by
    apply (Nat.le_div_iff_mul_le hr1).mpr
    simpa [count] using Nat.pow_le_pow_right hr1 (show 1 ≤ step b j from step_pos hb j)
  have hfac : u.factorial * v ≤ 2^(d.factorial*d) :=
    (Nat.mul_le_mul (Nat.factorial_le (show u ≤ d by omega)) (show v ≤ d by omega)).trans
      (Nat.lt_two_pow_self (n := d.factorial*d)).le
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ hfac).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ d.factorial*d * prevBits b r j + prevBits b r j * d :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) (Nat.mul_le_mul_left _ (by omega))
    _ = (d.factorial*d+d) * prevBits b r j := by ring
    _ ≤ r * prevBits b r j := Nat.mul_le_mul_right _ (by omega)
    _ ≤ count b r j := Nat.mul_div_le _ _

theorem height_littleO {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) :
    (fun r => Real.log ((2:ℝ)^count b r (j r))) =o[atTop]
      (fun r => Real.log (degree b r (j r) : ℝ)) := by
  simp only [Real.log_pow]
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [(scale_limits hb hj).2.2.2.def hε] with r h
  refine le_trans ?_ h
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end Q484.Scales
