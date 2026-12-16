import Q484.Compression.Columns
import Q484.Smooth.ShiftLetters

namespace Q484.Corners

open Q484.Smooth Q484.Compression

variable {W I R : Type*} [Fintype W] [Fintype I] [Fintype R]
  [DecidableEq W] [DecidableEq I] [DecidableEq R]

/-- Column convention. The local permutation acts separately in each box. -/
noncomputable def insideMatrix (W : Type*) [DecidableEq W] (σ : Equiv.Perm I) (c : ℂ) :
    Matrix (W × I) (W × I) ℂ :=
  Matrix.of fun i j => if i = (j.1, σ j.2) then c else 0

/-- Charge each crossing to a register, allowing overlaps between charges. -/
theorem cross_rank_le_sum (A : Matrix (W × I) (W × I) ℂ)
    (σ : Equiv.Perm I) (c : ℂ) (bad : R → Finset (W × I))
    (inside : ∀ j, (∀ r, j ∉ bad r) → ∀ i,
      A i j = if i = (j.1, σ j.2) then c else 0) :
    (A - insideMatrix W σ c).rank ≤ ∑ r, (bad r).card := by
  refine (rank_sub_le_bad_card A _ (Finset.univ.biUnion bad) ?_).trans
    Finset.card_biUnion_le
  intro j hj i
  exact inside j (fun r h => hj (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h⟩)) i

variable {N : ℕ} [NeZero N]

def boxPosition (origin : W → R → ℤ) (j : W × (R → Fin N)) : R → ℤ :=
  fun r => origin j.1 r + (j.2 r).val

/-- The restriction of global translation to the selected boxes.
A column whose destination is absent vanishes. -/
noncomputable def globalMatrix (N : ℕ) (origin : W → R → ℤ) (u : R → ℤ) (c : ℂ) :
    Matrix (W × (R → Fin N)) (W × (R → Fin N)) ℂ :=
  Matrix.of fun i j => if boxPosition origin i = boxPosition origin j + u then c else 0

/-- Paper lines 708–712, full boxes. The partial rectangle is charged separately.
The global position map being injective expresses disjointness of the boxes. -/
theorem cross_grid_rank (origin : W → R → ℤ)
    (disjoint : Function.Injective (boxPosition (N := N) origin)) (u : R → ℤ) (c : ℂ) :
    (globalMatrix N origin u c - insideMatrix W (shiftLetters N u) c).rank * N ≤
      Fintype.card (W × (R → Fin N)) * ∑ r, (u r).natAbs := by
  let bad := (Finset.univ : Finset W) ×ˢ crossingRows N u
  have hr : (globalMatrix N origin u c - insideMatrix W (shiftLetters N u) c).rank ≤
      bad.card := by
    apply rank_sub_le_bad_card
    intro j hj i
    have h : j.2 ∉ crossingRows N u :=
      fun hmem => hj (Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩)
    have he : boxPosition origin (j.1, shiftLetters N u j.2) = boxPosition origin j + u := by
      funext r
      change origin j.1 r + ((shiftLetters N u j.2 r).val : ℤ) =
        origin j.1 r + (j.2 r).val + u r
      rw [shiftLetters_inside u j.2 h r, add_assoc]
    simp only [globalMatrix, insideMatrix, Matrix.of_apply, ← he, disjoint.eq_iff]
  refine (Nat.mul_le_mul_right N hr).trans ?_
  rw [show bad.card = Fintype.card W * (crossingRows N u).card by
    simp only [bad, Finset.card_product, Finset.card_univ], Fintype.card_prod,
    Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by simpa using crossingRows_card N u)

end Q484.Corners
