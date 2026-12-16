import Q484.Compression.ChainBudget

namespace Q484.Smooth
open Q484.Compression

variable {I E S W : Type*} [Fintype I] [DecidableEq I]

/-- Simultaneous rounding of the output, stations and input in a slice. -/
theorem slice_round_error (A B : S → Matrix I I ℂ) (word : W → List S)
    (out out' : Matrix E I ℂ) (input input' : Matrix I E ℂ) (R δ : ℝ)
    (h : ∀ s i j, entryApprox R δ (A s i j) (B s i j))
    (ho : ∀ i j, entryApprox R δ (out i j) (out' i j))
    (hi : ∀ i j, entryApprox R δ (input i j) (input' i j))
    (x : W × E × E) :
    ‖slice A word out input x - slice B word out' input' x‖ ≤
      (Fintype.card I : ℝ)^((word x.1).length + 1) *
      ((word x.1).length + 2 : ℕ) * R^((word x.1).length + 1) * δ := by
  have hh (w : List S) :
      List.Forall₂ (fun X Y : Matrix I I ℂ => ∀ i j, entryApprox R δ (X i j) (Y i j))
        (w.map A) (w.map B) := by
    induction w with
    | nil => exact .nil
    | cons s w ih => exact .cons (h s) ih
  have bound := entryApprox.sum (fun i => (ho x.2.1 i).mul
    (roundedChain _ _ input input' R δ (hh (word x.1)) hi i x.2.2))
  unfold slice
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine bound.2.2.trans_eq ?_
  simp only [List.length_map, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  ring

end Q484.Smooth
