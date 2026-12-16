import Mathlib

namespace Q484.Scales

theorem physical_cut {U s m : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U) (hm : U^500 ≤ m) :
    (5*U*(U^100)+2*(2*U^2)+6+(5*(2*U^2)+6)*(s+2)*(U^100)+U^380) * (4*U^102) ≤ m := by
  have h1 : 1 ≤ U := by omega
  have hp (a b : ℕ) (h : a ≤ b) : U^a ≤ U^b := Nat.pow_le_pow_right h1 h
  have h2 : 1 ≤ U^2 := one_le_pow₀ h1
  have hA : 5*U*(U^100) ≤ 5*U^380 := by
    rw [mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_left _ (hp _ _ (by decide))
  have hB : 2*(2*U^2)+6 ≤ 10*U^380 := by
    have := hp 2 380 (by decide)
    omega
  have hC : (5*(2*U^2)+6)*(s+2)*(U^100) ≤ 32*U^380 := by
    calc
      _ ≤ (16*U^2)*(2*U)*(U^100) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 32*U^103 := by
        rw [show 103 = 2 + 1 + 100 by decide, pow_add U 3 100, pow_succ U 2]
        ring
      _ ≤ 32*U^380 := Nat.mul_le_mul_left _ (hp _ _ (by decide))
  calc
    _ ≤ (48*U^380)*(4*U^102) := Nat.mul_le_mul_right _ (by omega)
    _ = 192*(U^380*U^102) := by ring
    _ ≤ U*(U^380*U^102) := Nat.mul_le_mul_right _ (by omega)
    _ = U^483 := by rw [← pow_add, ← pow_succ']
    _ ≤ U^500 := hp _ _ (by decide)
    _ ≤ m := hm

end Q484.Scales
