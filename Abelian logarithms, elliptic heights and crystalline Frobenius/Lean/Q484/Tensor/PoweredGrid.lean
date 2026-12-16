import Q484.Tensor.Path
import Q484.Tensor.Degree

namespace Q484.Tensor
open MvPolynomial

-- Lines 778–809. All coordinates of the powered array use identical
-- weights. Neither grid evaluations nor weights require local norm bounds.
theorem powered_grid_error {K I J V : Type*} [NormedField K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (t d : ℕ) (p : Matrix I J (MvPolynomial V K))
    (hp : ∀ i j, (p i j).totalDegree ≤ d)
    (x : V → K) (M : Matrix I J K) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hf : ∀ i j, ‖M i j‖ ≤ B)
    (hg : ∀ i j, ‖eval x (p i j)‖ ≤ B)
    (he : ∀ i j, ‖M i j - eval x (p i j)‖ ≤ δ)
    (i : Fin t → I) (j : Fin t → J) :
    ‖pathTensor M i j -
      ∑ a : V → Fin (t * d + 1),
        pathTensor (p.map (eval (fun v => ((a v).val : K)))) i j *
        ∏ v, (Lagrange.basis Finset.univ (fun k : Fin (t * d + 1) => (k.val : K))
          (a v)).eval (x v)‖ ≤ δ * B ^ t := by
  simp only [pathTensor, Matrix.of_apply, Matrix.map_apply]
  rw [← sampleTensorGrid (fun r => p (i r) (j r)) (fun r => hp _ _) x]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    conjugate_path_error ultra Finset.univ (fun r => M (i r) (j r))
      (fun r => eval x (p (i r) (j r))) hB hd (fun r _ => hf _ _)
      (fun r _ => hg _ _) (fun r _ => he _ _)

end Q484.Tensor
