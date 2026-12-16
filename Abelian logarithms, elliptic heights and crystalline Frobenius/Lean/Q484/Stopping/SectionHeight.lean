import Q484.Scales.Height

namespace Q484.Stopping
open Q484.Scales

/-- Height estimate for a pivot block augmented with fixed rows of size T. -/
theorem section_height_bound {b r j d u v T : ℕ} (hb : 0 < b)
    (hr : d.factorial*d+d+T*d+1 ≤ r) (hu : u+v=d) :
    u.factorial * (max (2^prevBits b r j) T)^u * v ≤ 2^count b r j := by
  have hr1 : 1 ≤ r := by omega
  have h1 : 1 ≤ prevBits b r j := by
    apply (Nat.le_div_iff_mul_le hr1).mpr
    simpa [count] using Nat.pow_le_pow_right hr1 (show 1 ≤ step b j from step_pos hb j)
  have hfac : u.factorial * v ≤ 2^(d.factorial*d) :=
    (Nat.mul_le_mul (Nat.factorial_le (show u ≤ d by omega)) (show v ≤ d by omega)).trans
      (Nat.lt_two_pow_self (n := d.factorial*d)).le
  have hmax : max (2^prevBits b r j) T ≤ 2^(prevBits b r j + T) := by
    exact max_le (Nat.pow_le_pow_right (by decide) (by omega))
      ((Nat.lt_two_pow_self (n := T)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul hfac (Nat.pow_le_pow_left hmax u)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ d.factorial*d + (prevBits b r j + T) * d :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (show u ≤ d by omega))
    _ = (d.factorial*d + T*d) + prevBits b r j * d := by ring
    _ ≤ (d.factorial*d + T*d) * prevBits b r j + prevBits b r j * d :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) le_rfl
    _ = (d.factorial*d+d+T*d) * prevBits b r j := by ring
    _ ≤ r * prevBits b r j := Nat.mul_le_mul_right _ (by omega)
    _ ≤ count b r j := Nat.mul_div_le _ _

end Q484.Stopping
