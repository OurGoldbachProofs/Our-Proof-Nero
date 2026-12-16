import Q484.Height.BernardiTaylor

namespace Q484.Height
open PowerSeries

theorem bernardiTaylor_derivative {K : Type*} [CommRing K] (σ : PowerSeries K) (u : K) :
    derivative (bernardiTaylor σ u) = bernardiTaylor (derivative σ) u := by
  ext i n
  rw [coeff_derivative, ← Nat.cast_add_one, mul_comm _ (((i+1 : ℕ) : PowerSeries K)),
    ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, bernardiTaylor_coeff, bernardiTaylor_coeff, coeff_derivative,
    ← Nat.add_assoc]
  have h := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq (n+i) i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination -coeff (n+i+1) σ * u^n * h

end Q484.Height
