import Q484.Scales.PhysicalDefs

namespace Q484.Scales

theorem physical_length_bound {U s b k m : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U)
    (hm : U^500 ≤ m) (hb : b ≤ m^10) (hk : k ≤ m^3) :
    physicalLength U s b k ≤ m^20 := by
  have hu1 : 1 ≤ U := by omega
  have hum : U ≤ m := by
    simpa using (Nat.pow_le_pow_right hu1 (by decide : 1 ≤ 500)).trans hm
  have hm1 : 1 ≤ m := hu1.trans hum
  have hpow : U^100 ≤ m :=
    (Nat.pow_le_pow_right hu1 (by decide : 100 ≤ 500)).trans hm
  have hsize : b + k + 1 ≤ 3 * m^10 := by
    have hk' := hk.trans (Nat.pow_le_pow_right hm1 (by decide : 3 ≤ 10))
    have h : 1 ≤ m^10 := one_le_pow₀ hm1
    omega
  have h15 : 15 ≤ m^8 := by
    have h : m ≤ m^8 := by
      simpa using Nat.pow_le_pow_right hm1 (by decide : 1 ≤ 8)
    omega
  unfold physicalLength
  calc
    _ ≤ 3 * m^10 + m * (3 * m^10 + m * (3 * m^10 + 3 * m^10) + 3 * m^10) :=
      Nat.add_le_add hsize (Nat.mul_le_mul hpow (Nat.add_le_add
        (Nat.add_le_add hsize (Nat.mul_le_mul (hs.trans hum)
          (Nat.add_le_add hsize hsize))) hsize))
    _ = 3 * m^10 + 6 * m^11 + 6 * m^12 := by ring
    _ ≤ 3 * m^12 + 6 * m^12 + 6 * m^12 := by
      have h₁ := Nat.pow_le_pow_right hm1 (by decide : 10 ≤ 12)
      have h₂ := Nat.pow_le_pow_right hm1 (by decide : 11 ≤ 12)
      omega
    _ = 15 * m^12 := by ring
    _ ≤ m^8 * m^12 := Nat.mul_le_mul_right _ h15
    _ = m^20 := by ring

end Q484.Scales
