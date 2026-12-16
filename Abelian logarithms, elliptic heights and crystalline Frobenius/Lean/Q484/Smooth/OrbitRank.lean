import Q484.Smooth.LargeActive
import Q484.Smooth.TensorColumn

namespace Q484.Smooth

variable {R Y F V : Type*} [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N] [AddCommGroup V]

set_option maxHeartbeats 900000 in
theorem orbitColumn_rank (T : V → Matrix Y Y ℂ) (ha : ∀ a b, T (a + b) = T a * T b)
    (p : (R → ℤ) →+ V) (y₀ : Y → ℂ) (u : R → ℤ) (f : (R → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) (hDA : D * A = 1)
    (hA : ∀ y i, A y (f i) = (T (p (fun r => (i r).val))).mulVec y₀ y) :
    (A.submatrix id f * tensorCyclicShift N u * D.submatrix f id -
      T (p (-u))).rank * N ≤
      Fintype.card (R → Fin N) * ∑ r, (u r).natAbs +
      (Fintype.card Y - Fintype.card (R → Fin N)) * N := by
  let X := fun x : R → ℤ => (T (p x)).mulVec y₀
  have ht (x : R → ℤ) : (T (p (-u))).mulVec (X x) = X (x - u) := by
    unfold X
    rw [Matrix.mulVec_mulVec, ← ha, ← map_add, sub_eq_add_neg, add_comm (-u)]
  have hh := tensorColumn_rank N u X (T (p (-u))) ht
  have eq : A.submatrix id f = Matrix.of (fun y (i : R → Fin N) =>
      X (fun r => (i r).val) y) := by
    ext y i : 1
    exact hA y i
  have h := largeActive_rank f A D hDA (T (p (-u))) u
  have hneg (B : Matrix Y Y ℂ) : (-B).rank ≤ B.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right
      (-1 : Matrix Y Y ℂ) B
  rw [← neg_sub (T (p (-u)))]
  refine (Nat.mul_le_mul_right N ((hneg _).trans h)).trans ?_
  rw [Nat.add_mul, eq]
  exact Nat.add_le_add_right hh _

end Q484.Smooth
