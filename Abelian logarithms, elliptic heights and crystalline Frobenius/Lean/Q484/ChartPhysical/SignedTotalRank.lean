import Mathlib

namespace Q484.ChartPhysical

theorem signedTotalRank {R : ℝ} (hR : 1 ≤ R) {c c₀ n d corr lift bad tubes r : ℕ}
    (hr : r ≤ 2*d*n / ⌊R⌋₊^40 + (corr + lift + tubes))
    (ht : tubes * ⌊R⌋₊^40 ≤ n)
    (hl : lift ≤ bad + corr)
    (hc : corr * ⌊R^31⌋₊ ≤ 2*c*n)
    (hb : bad * ⌊R^31⌋₊ ≤ n*(1+c₀)) :
    r * ⌊R⌋₊^31 ≤ (2*d+4*c+c₀+2)*n := by
  have hpow : ⌊R⌋₊^31 ≤ ⌊R⌋₊^40 :=
    Nat.pow_le_pow_right (Nat.floor_pos.mpr hR) (by decide)
  have hfloor : ⌊R⌋₊^31 ≤ ⌊R^31⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ R)) _
  have hcorr := (Nat.mul_le_mul_left corr hfloor).trans hc
  have hbad := (Nat.mul_le_mul_left bad hfloor).trans hb
  have htube := (Nat.mul_le_mul_left tubes hpow).trans ht
  have hboundary : (2*d*n / ⌊R⌋₊^40) * ⌊R⌋₊^31 ≤ 2*d*n := (Nat.mul_le_mul_left (2*d*n / ⌊R⌋₊^40) hpow).trans ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr hR) 40)).mp le_rfl)
  have hlift : lift * ⌊R⌋₊^31 ≤ n*(1+c₀) + 2*c*n := by
    refine (Nat.mul_le_mul_right _ hl).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add hbad hcorr
  refine (Nat.mul_le_mul_right _ hr).trans ?_
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact (Nat.add_le_add hboundary (Nat.add_le_add (Nat.add_le_add hcorr hlift) htube)).trans
    (le_of_eq (by ring))

#print axioms signedTotalRank
end Q484.ChartPhysical
