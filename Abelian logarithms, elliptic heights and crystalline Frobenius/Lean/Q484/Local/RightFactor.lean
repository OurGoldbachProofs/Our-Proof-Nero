import Q484.Local.Correction
import Q484.Local.Lagrange

namespace Q484.Local
variable {K I D : Type*} [Field K] [DecidableEq I] [Fintype I]
  [DecidableEq D] [Fintype D]

/-- Lines 936–944. The same global matrix V acts on every array.
On exceptional rows only the interpolation error survives. -/
theorem right_factor_rows (x : I → K) (hx : Function.Injective x)
    (S : Finset I) (c : ℕ) (hc : S.card ≤ c) (V : Matrix (Fin c) I K)
    (A : Matrix (I × D) (I × D) K)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0) :
    let C := 1 - rowTensor D (rowVandermonde x c * V)
    (1 - C).rank ≤ c * Fintype.card D ∧
    ∀ i ∈ S, ∀ a j, (A * C) (i, a) j =
      (A * rowTensor D (rowVandermonde x c * (rowLagrange x S c - V))) (i, a) j := by
  intro C
  constructor
  · simpa only [C, Fintype.card_fin] using
      (commonCorrection_rank (D := D) (rowVandermonde x c) V)
  intro i hi a j
  have vanish := commonCorrection_exceptional (rowVandermonde x c)
    (rowLagrange x S c) A block i (rowLagrange_identity x hx S c hc i hi) a j
  have decomp : C = (1 - rowTensor D (rowVandermonde x c * rowLagrange x S c)) +
      rowTensor D (rowVandermonde x c * (rowLagrange x S c - V)) := by
    dsimp only [C]
    rw [Matrix.mul_sub]
    ext u v
    by_cases h : u.2 = v.2 <;>
      simp [rowTensor, Matrix.sub_apply, h] <;> abel
  rw [decomp, mul_add, Matrix.add_apply, vanish, zero_add]

end Q484.Local


