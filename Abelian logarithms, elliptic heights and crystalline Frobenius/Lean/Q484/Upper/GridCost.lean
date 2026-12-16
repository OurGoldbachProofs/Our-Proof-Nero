import Q484.Tensor.ActualCost
import Q484.Upper.GridNonzero
import Q484.Smooth.IdealNorm

namespace Q484.Upper
open NumberField Q484.Smooth Q484.Readout Q484.Tensor Real

theorem grid_cost {K : Type} [Field K] [NumberField K] {s d : ℕ}
    (A : Entry s d → K) (hA : ∃ j, A j ≠ 0)
    (G : Ideal (𝓞 K)) (hG : G ≠ ⊥) (hden : ∀ j, IdealClears G (A j))
    (q t : ℕ) {cost : ℝ}
    (budget : logb 2 (Module.finrank ℚ K : ℝ) +
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
      q + t * (normalizedLogNorm G / log 2) + q ≤ cost) :
    logb 2 (Module.finrank ℚ K : ℝ) +
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
      q + t * (logb 2 (FractionalIdeal.absNorm (shiftFraction 0 A hA) : ℝ) /
        (Module.finrank ℚ K : ℝ)) + q ≤ cost := by
  have hn : normalizedLogNorm G / log 2 =
      logb 2 (Ideal.absNorm G : ℝ) / (Module.finrank ℚ K : ℝ) := by
    unfold normalizedLogNorm Real.logb
    simp only [div_eq_mul_inv]
    ring
  rw [hn] at budget
  apply le_sub_iff_add_le.mp
  exact actualSingleCost G hG
    (Matrix.of fun i j => A (i,j)) (fun i j => hden (i,j)) q t _ 
    (le_sub_iff_add_le.mpr budget) hA

end Q484.Upper
