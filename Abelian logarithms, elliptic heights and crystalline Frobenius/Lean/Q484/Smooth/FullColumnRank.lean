import Q484.Smooth.FullColumn
import Q484.Smooth.LargeActive
import Q484.Smooth.TensorColumn

namespace Q484.Smooth

variable {R Λ F : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

set_option maxHeartbeats 900000 in
theorem fullColumn_rank (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (u : R → ℤ) (f : (R → Fin N) ↪ F) (A : Matrix (Fin J × Λ) F ℂ)
    (D : Matrix F (Fin J × Λ) ℂ) (hDA : D * A = 1)
    (hA : ∀ y i, A y (f i) = fullColumn J a b (fun r => (i r).val) y) :
    (A.submatrix id f * tensorCyclicShift N u * D.submatrix f id -
      fullAction J a b u).rank * N ≤
      Fintype.card (R → Fin N) * ∑ r, (u r).natAbs +
      (Fintype.card (Fin J × Λ) - Fintype.card (R → Fin N)) * N := by
  have hh := tensorColumn_rank N u (fullColumn J a b) (fullAction J a b u)
    (fullAction_column J a b u)
  have eq : A.submatrix id f = Matrix.of (fun y (i : R → Fin N) =>
      fullColumn J a b (fun r => (i r).val) y) := by
    ext y i : 1
    exact hA y i
  have h := largeActive_rank f A D hDA (fullAction J a b u) u
  have hneg (X : Matrix (Fin J × Λ) (Fin J × Λ) ℂ) : (-X).rank ≤ X.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right
      (-1 : Matrix (Fin J × Λ) (Fin J × Λ) ℂ) X
  rw [← neg_sub (fullAction J a b u)]
  refine (Nat.mul_le_mul_right N ((hneg _).trans h)).trans ?_
  rw [Nat.add_mul,eq]
  exact Nat.add_le_add_right hh _

end Q484.Smooth
