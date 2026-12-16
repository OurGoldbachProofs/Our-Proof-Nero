import Mathlib

namespace Q484.Rank

open Matrix MvPolynomial

private theorem rank_witness {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) :
    ∃ (L : Matrix (Fin A.rank) ι ℚ) (R : Matrix κ (Fin A.rank) ℚ),
      L * A * R = 1 := by
  classical
  suffices ∀ r : ℕ, (Aᵀ * A).rank = r →
      ∃ (L : Matrix (Fin r) ι ℚ) (R : Matrix κ (Fin r) ℚ),
        L * A * R = 1 from this _ A.rank_transpose_mul_self
  intro r hr
  subst r
  obtain ⟨V, U, e, _, _, h⟩ := (Aᵀ * A).exists_rank_normal_form
  let p : Fin (Aᵀ * A).rank → κ := fun i => e.symm (Sum.inl i)
  refine ⟨(V * Aᵀ).submatrix p id, U.submatrix id p, ?_⟩
  rw [← Matrix.mul_assoc V] at h
  ext i j
  have hij := congrArg (fun B : Matrix κ κ ℚ => B (p i) (p j)) h
  simpa [Matrix.mul_apply, p, Matrix.submatrix_apply] using hij

private theorem map_constant {σ ι κ : Type*} (y : σ → ℚ) (L : Matrix ι κ ℚ) :
    (L.map (C (σ := σ))).map (aeval y) = L := by
  ext i j
  simp

private theorem map_triple {σ ι κ δ F : Type*} [Fintype ι] [Fintype κ]
    [Field F] [CharZero F] (z : σ → F) (L : Matrix δ ι (MvPolynomial σ ℚ))
    (M : Matrix ι κ (MvPolynomial σ ℚ)) (R : Matrix κ δ (MvPolynomial σ ℚ)) :
    (L * M * R).map (aeval z) = L.map (aeval z) * M.map (aeval z) * R.map (aeval z) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
-- Paper line 4168. Compress to a square witness before taking a determinant.
theorem rank_aeval_le {σ ι κ K : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype κ] (M : Matrix ι κ (MvPolynomial σ ℚ))
    {x : σ → K} (hx : AlgebraicIndependent ℚ x) (y : σ → ℚ) :
    (M.map (aeval y)).rank ≤ (M.map (aeval x)).rank := by
  classical
  obtain ⟨L, R, h⟩ := rank_witness (M.map (aeval y))
  let N := L.map (C (σ := σ)) * M * R.map (C (σ := σ))
  have hy : N.map (aeval y) = 1 := by
    unfold N
    rw [map_triple]
    rw [map_constant, map_constant, h]
  have hd : (N.map (aeval x)).det ≠ 0 := by
    intro hz
    have hx0 : aeval x N.det = 0 := by
      rw [AlgHom.map_det]
      exact hz
    have hn : N.det = 0 := hx (hx0.trans (map_zero (aeval x)).symm)
    have hy0 : (N.map (aeval y)).det = 0 := by
      exact ((aeval y).map_det N).symm.trans (by rw [hn, map_zero])
    rw [hy, Matrix.det_one] at hy0
    exact one_ne_zero hy0
  have he := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at he
  refine he.symm.le.trans ?_
  unfold N
  rw [map_triple]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Q484.Rank

