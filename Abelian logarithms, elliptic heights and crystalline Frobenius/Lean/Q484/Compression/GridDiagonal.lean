import Q484.Smooth.GridSlice
import Q484.Compression.ProductRank

noncomputable section
namespace Q484.Compression
open Q484.Smooth

/-- The test label supplies the active coordinate even without positivity
assumptions. For m = 0 or s = 0 the label type is empty. -/
def gridActive {m s : ℕ} (t : Fin (m*s) × Bool) : Fin m :=
  ((finProdFinEquiv (m := m) (n := s)).symm t.1).1

def gridFactor (N s m : ℕ) (x : ℝ) (t : Fin (m*s) × Bool)
    (j : Fin m) (z : Fin N) : ℂ :=
  let a := (finProdFinEquiv (m := m) (n := s)).symm t.1
  if j = gridActive t then
    (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) t.2
      ((2 : ℝ)^a.2.val * (z.val / (N : ℝ))) : ℂ)
  else 1

theorem gridFactor_inactive (N s m : ℕ) (x : ℝ) (t : Fin (m*s) × Bool)
    (j : Fin m) (h : j ≠ gridActive t) : gridFactor N s m x t j = fun _ => 1 := by
  funext z
  simp [gridFactor, h]

theorem gridValue_prod (N s m H : ℕ) (x : ℝ) (t : Fin (m*s) × Bool)
    (y : testGrid H m N) :
    gridValue N s m H x t y = ∏ j, gridFactor N s m x t j (y.2 j) := by
  rw [Finset.prod_eq_single_of_mem (gridActive t) (Finset.mem_univ _)]
  · simp [gridFactor, gridValue, gridActive]
  · intro j _ hj
    rw [gridFactor_inactive N s m x t j hj]

variable {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

theorem rank_sum_single (B M : ∀ j, Matrix (X j) (X j) ℂ) (a : J)
    (h : ∀ j, j ≠ a → B j = M j) (weight : J → ℕ) :
    (∑ j, (B j - M j).rank * weight j) = (B a - M a).rank * weight a := by
  apply Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
  intro j _ hj
  simp [h j hj]

theorem rank_piMatrix_difference_single (B M : ∀ j, Matrix (X j) (X j) ℂ)
    (a : J) (h : ∀ j, j ≠ a → B j = M j) :
    (piMatrix B - piMatrix M).rank ≤
      (B a - M a).rank * ∏ k ∈ Finset.univ.erase a, Fintype.card (X k) := by
  refine (rank_piMatrix_difference B M).trans_eq ?_
  exact rank_sum_single B M a h (fun j => ∏ k ∈ Finset.univ.erase j, Fintype.card (X k))

end Q484.Compression
