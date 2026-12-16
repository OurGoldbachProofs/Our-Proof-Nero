import Q484.Rank.Tensor

namespace Q484.Rank

variable {R : Type*} [Ring R] [Algebra ℚ R] [Nontrivial R]

/-- Two-sided quasi-inverses suffice in any rational algebra. -/
noncomputable abbrev divisionRingOfIntegerInverse
    (h : ∀ x : R, x ≠ 0 → ∃ (y : R) (n : ℤ), n ≠ 0 ∧
      x * y = n • (1 : R) ∧ y * x = n • (1 : R)) : DivisionRing R :=
  DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    obtain ⟨y, n, hn, hxy, hyx⟩ := h x hx
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    left
    refine ⟨⟨x, (n : ℚ)⁻¹ • y, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hxy, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hn']
    · rw [smul_mul_assoc, hyx, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hn']

variable {S : Type*} [Ring S]

theorem rationalTensor_mul (s t : S) :
    rationalTensor S (s * t) = rationalTensor S s * rationalTensor S t := by
  change TensorProduct.tmul ℤ (1 : ℚ) (s * t) =
    TensorProduct.tmul ℤ (1 : ℚ) s * TensorProduct.tmul ℤ (1 : ℚ) t
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem rationalTensor_one :
    rationalTensor S 1 = (1 : TensorProduct ℤ ℚ S) :=
  (Algebra.TensorProduct.one_def).symm

/-- A nonzero integer cannot kill the identity. This is the only
torsion-freeness needed to construct the division algebra. -/
theorem rationalTensor_nontrivial [CharZero S] : Nontrivial (TensorProduct ℤ ℚ S) := by
  refine ⟨⟨rationalTensor S 1, 0, ?_⟩⟩
  intro h
  obtain ⟨a, ha, hz⟩ := (rationalTensor_eq_zero_iff (1 : S)).mp h
  rw [zsmul_eq_mul, mul_one] at hz
  exact ha (by exact_mod_cast hz)

/-- §11. The isogeny inverse after clearing denominators in the endomorphism ring. -/
noncomputable abbrev rationalEndDivisionRing [CharZero S]
    (h : ∀ s : S, s ≠ 0 → ∃ (t : S) (n : ℕ), 0 < n ∧
      s * t = n • (1 : S) ∧ t * s = n • (1 : S)) :
    DivisionRing (TensorProduct ℤ ℚ S) := by
  letI := rationalTensor_nontrivial (S := S)
  apply divisionRingOfIntegerInverse
  intro x hx
  obtain ⟨a, ha, s, hs⟩ := rationalTensor_denominator x
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hs
    exact hx ((smul_eq_zero.mp hs).resolve_left (by exact_mod_cast ha))
  obtain ⟨t, n, hn, hst, hts⟩ := h s hs0
  refine ⟨a • rationalTensor S t, n, by exact_mod_cast hn.ne', ?_, ?_⟩
  · rw [mul_smul_comm, ← smul_mul_assoc, hs, ← rationalTensor_mul, hst, map_nsmul,
      rationalTensor_one, natCast_zsmul]
  · rw [smul_mul_assoc, ← mul_smul_comm, hs, ← rationalTensor_mul, hts, map_nsmul,
      rationalTensor_one, natCast_zsmul]

end Q484.Rank
