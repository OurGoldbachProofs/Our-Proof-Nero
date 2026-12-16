import Q484.Spectral.StationEmbedding
import Q484.Spectral.LastFactorCost

namespace Q484.Spectral

variable {s : ℕ} {U : ℝ}

theorem lastGeometry (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U) :
    cartesianLength (extendedPosition s U (lastPlace hs (.inl false)))
      (extendedPosition s U (lastPlace hs (.inr ()))) =
        stationProjection (stationAbscissa s U) s s ∧
    cartesianLength (extendedPosition s U (lastPlace hs (.inl true)))
      (extendedPosition s U (lastPlace hs (.inr ()))) =
        stationLength (stationAbscissa s U) (U ^ 20)⁻¹ s s ∧
    0 ≤ stationProjection (stationAbscissa s U) s s ∧
    0 ≤ stationLength (stationAbscissa s U) (U ^ 20)⁻¹ s s := by
  have last : (finalStation hs).val + 1 = s := by
    simp [finalStation, Fin.rev]
    <;> omega
  have hend := (stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsize).2.1
  have hright : extendedPosition s U (lastPlace hs (.inr ())) = (1, 0) := by
    simp [extendedPosition, chainPosition, lastPlace]
  rw [hright]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lastPlace, extendedPosition, last, stationProjection, ite_true,
      cartesianLength, hend]
    rw [show ((1 : ℝ) / 2 - 1) ^ 2 + (0 - 0) ^ 2 = (1 - 1 / 2) ^ 2 by ring,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
  · simp only [lastPlace, extendedPosition, chainPosition, last, stationLength,
      ite_true, cartesianLength, stationPoint]
    congr 1
    ring
  · rw [stationProjection, ite_eq_left rfl, hend]
    norm_num
  · rw [stationLength, ite_eq_left rfl]
    exact Real.sqrt_nonneg _

end Q484.Spectral
