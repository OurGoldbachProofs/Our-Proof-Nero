import Mathlib
import Q484.Tensor.Rank

namespace Q484.Compression

open Matrix
open scoped Kronecker

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem factor_through_rank (A : Matrix I I K) :
    ∃ U : Matrix I (Fin A.rank) K, ∃ V : Matrix (Fin A.rank) I K, A = U * V := by
  classical
  let b := Module.finBasis K (LinearMap.range A.mulVecLin)
  let col (j : I) : LinearMap.range A.mulVecLin :=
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

theorem rank_kronecker_le (A : Matrix I I K) (B : Matrix J J K) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨U, V, hA⟩ := factor_through_rank A
  obtain ⟨W, Z, hB⟩ := factor_through_rank B
  have h : A ⊗ₖ B = (U ⊗ₖ W) * (V ⊗ₖ Z) := by
    rw [← Matrix.mul_kronecker_mul, ← hA, ← hB]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa using (U ⊗ₖ W).rank_le_card_width)

theorem rank_kronecker_sub_le (A C : Matrix I I K) (B D : Matrix J J K) :
    ((A ⊗ₖ B) - (C ⊗ₖ D)).rank ≤ (A - C).rank * B.rank + C.rank * (B - D).rank := by
  classical
  have h : (A ⊗ₖ B) - (C ⊗ₖ D) = ((A - C) ⊗ₖ B) + (C ⊗ₖ (B - D)) := by
    ext i j
    change A i.1 j.1 * B i.2 j.2 - C i.1 j.1 * D i.2 j.2 =
      (A i.1 j.1 - C i.1 j.1) * B i.2 j.2 + C i.1 j.1 * (B i.2 j.2 - D i.2 j.2)
    ring
  rw [h]
  exact (Q484.Tensor.rankSumBound _ _).trans
    (Nat.add_le_add (rank_kronecker_le _ _) (rank_kronecker_le _ _))

end Q484.Compression


