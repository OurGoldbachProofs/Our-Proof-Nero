import Q484.Compression.ModeBlocks
import Q484.Compression.ProductChain

noncomputable section
namespace Q484.Compression

variable {J X I A : Type*} [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X]

theorem mode_product_rank
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (B : J → Matrix X X ℂ) (d : J → A → ℂ) (r : J → ℕ)
    (hb : ∀ j, (i j * B j * p j -
      Matrix.diagonal (fun y : I × A => d j y.2)).rank ≤ r j) :
    (piMatrix i * piMatrix B * piMatrix p -
      Matrix.diagonal (fun y : J → I × A => ∏ j, d j (y j).2)).rank ≤
      ∑ j, r j * ∏ _k ∈ Finset.univ.erase j, Fintype.card (I × A) := by
  rw [piMatrix_mul, piMatrix_mul,
    ← piMatrix_diagonal (fun j (y : I × A) => d j y.2)]
  refine (rank_piMatrix_difference _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hb j)

theorem mode_product_pair
    (i : J → Matrix (I × A) X ℂ) (p : J → Matrix X (I × A) ℂ)
    (hp : ∀ j, p j * i j = 1) : piMatrix p * piMatrix i = 1 := by
  rw [piMatrix_mul]
  simp only [hp, piMatrix_one]

end Q484.Compression
