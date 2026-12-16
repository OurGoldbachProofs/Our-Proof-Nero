import Q484.Smooth.TensorShift
import Q484.Compression.BlockRank

namespace Q484.Smooth
open Q484.Compression

theorem blockCross {R Y L : Type*} [Fintype R] [DecidableEq R] [Fintype Y]
    {N : ℕ} (s : Finset L) (v : L → R → ℤ)
    (B C : (R → Fin N) → Matrix Y Y ℂ)
    (h : ∀ i, (∀ l ∈ s, i ∉ crossingRows N (v l)) → B i = C i) :
    (Matrix.blockDiagonal B - Matrix.blockDiagonal C).rank * N ≤
      Fintype.card (Y × (R → Fin N)) * ∑ l ∈ s, ∑ r, (v l r).natAbs := by
  classical
  let bad := s.biUnion (fun l => crossingRows N (v l))
  have hbad : bad.card * N ≤ Fintype.card (R → Fin N) * ∑ l ∈ s, ∑ r, (v l r).natAbs := by
    refine (Nat.mul_le_mul_right N (Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => by simpa only [Fintype.card_coe] using crossingRows_card N (v l)
  have eq : Matrix.blockDiagonal B - Matrix.blockDiagonal C =
      Matrix.blockDiagonal (fun i => B i - C i) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j <;> simp [Matrix.blockDiagonal,hij]
  rw [eq, Fintype.card_prod, mul_assoc]
  have hh : (Matrix.blockDiagonal (fun i => B i - C i)).rank ≤
      Fintype.card Y * bad.card := by
    refine (rank_blockDiagonal_le _).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ bad) (by
      intro i _ hi
      have he := h i (fun l hl hmem => hi (Finset.mem_biUnion.mpr ⟨l,hl,hmem⟩))
      simp [he])]
    simpa [mul_comm] using Finset.sum_le_sum (s := bad)
      (fun i _ => (B i - C i).rank_le_card_width)
  exact (Nat.mul_le_mul_right N hh).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hbad)

end Q484.Smooth
