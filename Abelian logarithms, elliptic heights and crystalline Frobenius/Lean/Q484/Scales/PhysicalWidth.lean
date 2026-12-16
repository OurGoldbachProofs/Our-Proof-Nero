import Mathlib

namespace Q484.Scales

theorem physical_width {U s : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U) :
    U ^ 100 ≤ 2 ^ (2 * U ^ 2) ∧ s + 2 ≤ 2 ^ (2 * U ^ 2) ∧ U ^ 2 ≤ 2 * U ^ 2 := by
  have he : 100 * U ≤ 2 * U ^ 2 := by
    nlinarith [Nat.mul_le_mul_right U hu]
  refine ⟨?_, ?_, by omega⟩
  · calc
      U ^ 100 ≤ (2 ^ U) ^ 100 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := U)).le _
      _ = 2 ^ (U * 100) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * U ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)
  · have h := Nat.lt_two_pow_self (n := 2 * U ^ 2)
    omega

theorem physical_charge {U r₁ waveCard charge : ℕ} (hu : 1024 ≤ U)
    (hr : r₁ ≤ 2 ^ U) (hw : waveCard ≤ 2 ^ U) (hc : charge ≤ 2 ^ (U ^ 2)) :
    r₁ + waveCard * charge ≤ 2 ^ (2 * U ^ 2) := by
  calc
    _ ≤ 2 ^ (U + U ^ 2) + 2 ^ U * 2 ^ (U ^ 2) :=
      Nat.add_le_add (hr.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.mul_le_mul hw hc)
    _ = 2 ^ (U + U ^ 2 + 1) := by
      rw [← pow_add, pow_succ (2 : ℕ) (U + U ^ 2), Nat.mul_two]
    _ ≤ 2 ^ (2 * U ^ 2) := Nat.pow_le_pow_right (by decide) (by
      nlinarith [Nat.mul_le_mul_right U hu])

end Q484.Scales
