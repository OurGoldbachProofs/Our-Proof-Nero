import Q484.Mixed.ExpJet

namespace Q484.Mixed
open MvPolynomial

variable {I : Type*} [Fintype I] (F : Type*) [Field F] [CharZero F]

theorem expLayer_clear (j : ℤ) {N : ℕ} (hN : N ≠ 0) (u : I → ℤ) (n : ℕ) :
    C ((N : F) ^ n * (n.factorial : F)) * expLayer ((j : F) / (N : F)) u n =
      MvPolynomial.map (Int.castRingHom F) ((C j * ∑ i, C (u i) * X i) ^ n) := by
  have hn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hj : (N : F) * ((j : F) / (N : F)) = (j : F) := by field_simp
  simp only [expLayer, map_pow, map_mul, map_sum, map_C, map_X, Int.coe_castRingHom]
  let P : MvPolynomial I F := ∑ i, C (u i : F) * X i
  calc
    _ = (C (N : F) * C ((j : F) / (N : F)) * P) ^ n *
        (C (n.factorial : F) * C ((n.factorial : F)⁻¹)) := by
          unfold P
          ring
    _ = _ := by
      rw [← map_mul, hj, ← map_mul, mul_inv_cancel₀ hn, map_one, mul_one]

theorem expLayer_coeff_int (j : ℤ) {N : ℕ} (hN : N ≠ 0) (u : I → ℤ)
    (n : ℕ) (d : I →₀ ℕ) :
    ∃ z : ℤ, (N : F) ^ n * (n.factorial : F) *
      (expLayer ((j : F) / (N : F)) u n).coeff d = (z : F) := by
  refine ⟨((C j * ∑ i, C (u i) * X i) ^ n).coeff d, ?_⟩
  have he := congrArg (fun P : MvPolynomial I F => P.coeff d) (expLayer_clear F j hN u n)
  simpa only [coeff_C_mul, coeff_map, Int.coe_castRingHom] using he

theorem expLayer_coeff_nat (j : ℕ) {N : ℕ} (hN : N ≠ 0) (u : I → ℤ)
    (n : ℕ) (d : I →₀ ℕ) :
    ∃ z : ℤ, (N : F) ^ n * (n.factorial : F) *
      (expLayer ((j : F) / (N : F)) u n).coeff d = (z : F) := by
  simpa only [Int.cast_natCast] using expLayer_coeff_int F (j : ℤ) hN u n d

end Q484.Mixed
