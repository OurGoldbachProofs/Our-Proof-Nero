import Mathlib

namespace Q484.Signed

open Matrix

/-- Two slopes for the same nonempty coordinate subspace are separated
by a symmetric specialization pulled back along the given change of basis. -/
theorem cmSlopeSep {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (B : Matrix ι ι K)
    (hB : IsUnit B.det) (e : κ ↪ ι) {c d : K} (hcd : c ≠ d) :
    ∃ (q : ι → K) (H : Matrix ι ι K), H.IsSymm ∧
      ((Bᵀ * (H + c • vecMulVec q q) * B).submatrix e e).det = 0 ∧
      ((Bᵀ * (H + d • vecMulVec q q) * B).submatrix e e).det ≠ 0 := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  let v : ι → K := fun i => if i = e k then 1 else 0
  let q := v ᵥ* B⁻¹
  let H := (d - c) • ((B⁻¹)ᵀ * B⁻¹) - d • vecMulVec q q
  have hv : q ᵥ* B = v := by
    unfold q
    rw [vecMul_vecMul, B.nonsing_inv_mul hB, vecMul_one]
  have ht : Bᵀ *ᵥ q = v := by rw [mulVec_transpose, hv]
  have hi : Bᵀ * (B⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, B.nonsing_inv_mul hB, transpose_one]
  have hs (t : K) : Bᵀ * (H + t • vecMulVec q q) * B =
      (d - c) • (1 : Matrix ι ι K) - d • vecMulVec v v + t • vecMulVec v v := by
    unfold H
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, ht, hv]
    rw [← Matrix.mul_assoc Bᵀ, hi, Matrix.one_mul, B.nonsing_inv_mul hB]
  refine ⟨q, H, ?_, ?_, ?_⟩
  · change Hᵀ = H
    simp only [H, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      transpose_vecMulVec]
  · rw [hs]
    apply det_eq_zero_of_row_eq_zero k
    intro j
    by_cases h : j = k
    · subst j
      simp [v, vecMulVec_apply]
      <;> ring
    · simp [v, vecMulVec_apply, e.injective.eq_iff, h, Ne.symm h]
  · rw [hs, sub_add_cancel]
    have he : ((d - c) • (1 : Matrix ι ι K)).submatrix e e =
        (d - c) • (1 : Matrix κ κ K) := by
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    rw [he, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (sub_ne_zero.mpr hcd.symm)

end Q484.Signed
