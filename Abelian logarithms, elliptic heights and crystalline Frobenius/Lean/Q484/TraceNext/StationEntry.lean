import Q484.Compression.ChainBudget
import Q484.Smooth.SliceWord
import Q484.Tensor.SliceMatrix

namespace Q484.TraceNext
open Q484.Compression Q484.Smooth Q484.Tensor

/-- The total Euclidean error bounds each entry after flattening the slices. -/
theorem entryTransfer {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {n : ℕ}
    (A B : Fin n × Bool → Matrix X X ℂ) (out : Matrix E X ℂ) (input : Matrix X E ℂ)
    {err : ℝ}
    (h : Real.sqrt (∑ a, ‖slice A word out input a - slice B word out input a‖^2) ≤ err) :
    ∀ i j, ‖sliceMatrix A word out input i j - sliceMatrix B word out input i j‖ ≤ err := by
  intro i j
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ‖slice A word out input a - slice B word out input a‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (i.1, i.2, j))
  have he := (Real.sqrt_le_sqrt hs).trans h
  rw [Real.sqrt_sq (norm_nonneg _)] at he
  simpa only [sliceMatrix, Matrix.of_apply, slice, Matrix.mul_assoc] using he

end Q484.TraceNext
