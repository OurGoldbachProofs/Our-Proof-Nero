import Q484.Compression.ProductRank
import Q484.Compression.Diagonal
import Q484.Compression.Projection

namespace Q484.Compression

variable {J L S E : Type*} [Fintype J] [DecidableEq J]
    {X Y : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

set_option maxHeartbeats 800000 in
theorem product_chain
    (i : ∀ j, Matrix (Y j) (X j) ℂ) (p : ∀ j, Matrix (X j) (Y j) ℂ)
    (hp : ∀ j, p j * i j = 1)
    (B : L → ∀ j, Matrix (X j) (X j) ℂ)
    (d : L → ∀ j, Y j → ℂ) (r : L → J → ℕ)
    (hb : ∀ l j, (i j * B l j * p j - Matrix.diagonal (d l j)).rank ≤ r l j)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (∀ j, X j) ℂ) (input : Matrix (∀ j, X j) E ℂ) :
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)
    let original := fun s => station (fun l => piMatrix (B l)) (terms s)
    let main := fun s => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, d l j (y j))) (terms s)
    (∀ s, (piMatrix i * original s * piMatrix p - main s).rank ≤
      ((terms s).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms s).map fun t => (t.2.map cost).sum).sum) ∧
    ∀ w : List S, out * piMatrix p *
      (w.map fun s => piMatrix i * original s * piMatrix p).prod * (piMatrix i * input) =
      out * (w.map original).prod * input := by
  intro cost original main
  have h : piMatrix p * piMatrix i = 1 := by
    rw [piMatrix_mul]
    simp only [hp, piMatrix_one]
  refine ⟨?_,fun w => padded_chain _ _ h original w out input⟩
  intro s
  rw [← rank_projection_sub_one _ _ h]
  apply diagonal_station_rank _ _ h (fun l => piMatrix (B l))
    (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, d l j (y j))) cost _ (terms s)
  intro l
  rw [piMatrix_mul, piMatrix_mul, ← piMatrix_diagonal (d l)]
  refine (rank_piMatrix_difference _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hb l j)

end Q484.Compression
