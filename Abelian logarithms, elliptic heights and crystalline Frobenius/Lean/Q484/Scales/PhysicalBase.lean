import Q484.Scales.PhysicalDefs

namespace Q484.Scales

theorem physical_base_bound {U s k W₀ m : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U)
    (hm : U^500 ≤ m) (hk : k ≤ m^3) (hw : W₀ ≤ m^3) :
    physicalBase U s k W₀ ≤ m^10 := by
  have hpow (n : ℕ) (hn : n ≤ 500) : U^n ≤ m :=
    (Nat.pow_le_pow_right (by omega) hn).trans hm
  have hU : U ≤ m := by simpa using hpow 1 (by decide)
  have hS := hs.trans hU
  have h₂ := hpow 2 (by decide)
  have h₁₀₀ := hpow 100 (by decide)
  have h₃₈₀ := hpow 380 (by decide)
  have h1 : 1 ≤ m := by omega
  have h4 (n : ℕ) (hn : n ≤ 4) : m^n ≤ m^4 := Nat.pow_le_pow_right h1 hn
  have h14 : m ≤ m^4 := by simpa using h4 1 (by decide)
  unfold physicalBase
  calc
    _ ≤ m+2*(2*m)+m^3+m^3*m+3+5*m+(2*m)+
        (2*m^3+2*(2*m)+5)*(m+1)+m^3+2*(2*m)+6 := by gcongr
    _ ≤ 100*m^4 := by
      ring_nf
      linarith only [h1, h14, h4 2 (by decide), h4 3 (by decide)]
    _ ≤ m*m^4 := Nat.mul_le_mul_right _ (by omega)
    _ = m^5 := (pow_succ' m 4).symm
    _ ≤ m^10 := Nat.pow_le_pow_right h1 (by decide)

end Q484.Scales
