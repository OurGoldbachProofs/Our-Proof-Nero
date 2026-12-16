import Q484.Corners.Cross
import Q484.Smooth.BlockFlatten

namespace Q484.Smooth
open Q484.Corners

variable {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  {N : ℕ} [NeZero N]

theorem insideMatrix_neg_eq_blockShiftLetter (f : R → ℤ) :
    insideMatrix W (shiftLetters N (-f)) 1 = blockShiftLetter N W f := by
  have h := blockShiftLetter_neg N W (-f)
  rw [neg_neg] at h
  rw [h]
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  simp only [insideMatrix,Matrix.of_apply,Matrix.submatrix_apply,Matrix.one_apply,
    Prod.map,id_eq]

theorem globalShiftBoundary_scaled (origin : W → R → ℤ)
    (h : Function.Injective (boxPosition (N := N) origin)) (f : R → ℤ) :
    (globalMatrix N origin (-f) 1 - blockShiftLetter N W f).rank * N ≤
      Fintype.card (W × (R → Fin N)) * ∑ i, (f i).natAbs := by
  have hr := cross_grid_rank origin h (-f) 1
  rw [insideMatrix_neg_eq_blockShiftLetter] at hr
  simpa only [Pi.neg_apply,Int.natAbs_neg] using hr

theorem globalShiftBoundary {k : ℕ} (origin : W → Fin k → ℤ)
    (h : Function.Injective (boxPosition (N := N) origin)) (f : Fin k → ℤ) :
    (globalMatrix N origin (-f) 1 - blockShiftLetter N W f).rank ≤
      Fintype.card W * N^(k-1) * ∑ i, (f i).natAbs := by
  have hr := globalShiftBoundary_scaled origin h f
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos N)
  refine hr.trans ?_
  cases k with
  | zero => simp
  | succ k =>
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.add_sub_cancel,pow_succ]
    exact le_of_eq (by ring)

end Q484.Smooth

