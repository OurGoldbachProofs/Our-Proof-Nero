import Q484.Tensor.Rank
import Q484.Smooth.ChainError

namespace Q484.TraceNext
open Q484.Tensor Q484.Smooth

variable {Ξ X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Only the small error is removed before telescoping. The rank comparison
is made separately after the change of basis, with no norm cost. -/
theorem localLetters (Z U : Ξ → Matrix X X ℂ) (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)
    (M : Ξ → Matrix Y Y ℂ) (B tol bound : ℝ) (err fee : ℕ)
    (hZ : ∀ l a b, ‖Z l a b‖ ≤ B)
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l = U l + L + E ∧ L.rank ≤ err ∧
      (∀ a b, ‖U l a b‖ ≤ bound) ∧ ∀ a b, ‖E a b‖ ≤ tol)
    (hM : ∀ l, (i * U l * p - M l).rank ≤ fee) :
    ∃ V : Ξ → Matrix X X ℂ,
      (∀ l a b, entryApprox (B+tol) tol (Z l a b) (V l a b)) ∧
      (∀ l, (i * V l * p - M l).rank ≤ err + fee) ∧
      (∀ l a b, ‖U l a b‖ ≤ bound) := by
  choose L E he hr hu hE using split
  refine ⟨fun l => U l + L l, ?_, ?_, hu⟩
  · intro l a b
    have h : Z l a b - (U l + L l) a b = E l a b := by
      rw [he, Matrix.add_apply, add_sub_cancel_left]
    have h₀ := (norm_nonneg _).trans (hE l a b)
    refine ⟨(hZ l a b).trans (le_add_of_nonneg_right h₀), ?_, ?_⟩
    · change ‖(U l + L l) a b‖ ≤ B + tol
      rw [show (U l + L l) a b = Z l a b - E l a b by rw [← h]; abel]
      exact (norm_sub_le _ _).trans (add_le_add (hZ l a b) (hE l a b))
    · rw [h]
      exact hE l a b
  · intro l
    rw [Matrix.mul_add, Matrix.add_mul, add_comm, add_sub_assoc]
    exact (rankSumBound _ _).trans (Nat.add_le_add
      (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hr l))
      (hM l))

/-- One simultaneous small-error subtraction for all letters. -/
theorem cleanLetters (Z T : Ξ → Matrix X X ℂ) (k : ℕ) (tol : ℝ)
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l - T l = L + E ∧
      k * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ tol) :
    ∃ V : Ξ → Matrix X X ℂ, (∀ l i j, ‖(Z l - V l) i j‖ ≤ tol) ∧
      ∀ l, k * (V l - T l).rank ≤ Fintype.card X := by
  choose L E he hr hE using split
  refine ⟨fun l => Z l - E l, ?_, ?_⟩
  · intro l i j
    simpa using hE l i j
  · intro l
    rw [sub_right_comm, he, add_sub_cancel_right]
    exact hr l

end Q484.TraceNext
