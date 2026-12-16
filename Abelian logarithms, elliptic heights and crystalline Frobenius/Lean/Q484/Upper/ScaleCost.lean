import Q484.Upper.GridCost
import Q484.Scales.UpperBudget

namespace Q484.Upper
open NumberField Q484.Smooth Q484.Readout Q484.Scales Real

theorem grid_scale_cost {K : Type} [Field K] [NumberField K] {s d : ℕ}
    (A : Entry s d → K) (hA : ∃ j, A j ≠ 0)
    (G J : Ideal (𝓞 K)) (hG : G ≠ ⊥) (hden : ∀ j, IdealClears G (A j))
    {m D t bits : ℕ} {U W a : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hd : 12 ≤ (D : ℝ) ^ (a / 2))
    (hU : 1 ≤ U) (ht : (t : ℝ) ≤ U ^ 100) (hs : (s : ℝ) ≤ U)
    (hb : (bits : ℝ) ≤ W) (hj : normalizedLogNorm J ≤ W * log 2)
    (hnorm : normalizedLogNorm G = 2 * ((bits : ℝ) * log 2) +
      (s : ℝ) * (2 * ((bits : ℝ) * log 2) + normalizedLogNorm J))
    (hfield : logb 2 (Module.finrank ℚ K : ℝ) +
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
        (m : ℝ) * (D : ℝ) ^ (a / 2))
    (hsize : 5 * U ^ 101 * W ≤ (m : ℝ) * (D : ℝ) ^ (a / 2)) :
    logb 2 (Module.finrank ℚ K : ℝ) +
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) +
      upperQ a m D + t * (logb 2 (FractionalIdeal.absNorm (shiftFraction 0 A hA) : ℝ) /
        (Module.finrank ℚ K : ℝ)) + upperQ a m D ≤
      (D : ℝ)^(-a) * 2 * (precision a m D / 3) :=
  grid_cost A hA G hG hden _ t (upper_grid_budget hm hD hd hfield
    ((grid_norm_budget hU ht hs hb hj hnorm).trans hsize))

end Q484.Upper
