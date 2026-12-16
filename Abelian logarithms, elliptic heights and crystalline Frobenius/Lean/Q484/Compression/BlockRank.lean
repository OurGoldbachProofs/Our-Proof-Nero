import Mathlib

namespace Q484.Compression
open Matrix

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

private theorem rectangle_factor_rank (A : Matrix X Y ℂ) :
    ∃ U : Matrix X (Fin A.rank) ℂ, ∃ V : Matrix (Fin A.rank) Y ℂ, A = U * V := by
  classical
  let b := Module.finBasis ℂ (LinearMap.range A.mulVecLin)
  let col (j : Y) : LinearMap.range A.mulVecLin :=
    ⟨A.mulVecLin (Pi.single j 1), Pi.single j 1, rfl⟩
  refine ⟨Matrix.of (fun i k => (b k).val i),
    Matrix.of (fun k j => b.repr (col j) k), ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => v.val i)
    (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul] at h
  have hc : (col j).val i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hc] at h
  rw [Matrix.mul_apply, ← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The intermediate coordinates for distinct boxes form a disjoint union. -/
theorem rank_blockDiagonal_le (A : I → Matrix X Y ℂ) :
    (Matrix.blockDiagonal A).rank ≤ ∑ i, (A i).rank := by
  classical
  choose U V h using fun i => rectangle_factor_rank (A i)
  let L : Matrix (X × I) (Σ i, Fin (A i).rank) ℂ :=
    Matrix.of fun x k => if x.2 = k.1 then U k.1 x.1 k.2 else 0
  let R : Matrix (Σ i, Fin (A i).rank) (Y × I) ℂ :=
    Matrix.of fun k y => if k.1 = y.2 then V k.1 k.2 y.1 else 0
  have he : Matrix.blockDiagonal A = L * R := by
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases hij : i = j
      · subst j
        have hx := congrArg (fun M : Matrix X Y ℂ => M x y) (h i)
        simpa [L,R, Matrix.blockDiagonal_apply, Matrix.mul_apply] using hx
      · simp [L,R, Matrix.blockDiagonal_apply,hij,Ne.symm hij]
    · intro k _ hk
      simp [L,Ne.symm hk]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa [Fintype.card_sigma] using L.rank_le_card_width)

end Q484.Compression
