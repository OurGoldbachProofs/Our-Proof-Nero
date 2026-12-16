import Q484.Spectral.StationSaving

namespace Q484.Spectral

variable {s : ℕ} {U C H γ : ℝ}

theorem stationEdgeNonneg (hpos : 0 < s) (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (i : Fin (s + 1)) :
    0 ≤ edgeExpense s (stationAbscissa s U) U C H i.val := by
  obtain ⟨_, hend, _, _, hm⟩ := stationAbscissa_bounds hpos hU hs
  have hp : 0 ≤ stationProjection (stationAbscissa s U) s i.val := by
    unfold stationProjection
    split
    · rename_i he
      rw [he, hend]
      norm_num
    · exact sub_nonneg.mpr (hm i.val (by omega))
  have hl : 0 ≤ stationLength (stationAbscissa s U) (U ^ 20)⁻¹ s i.val := by
    unfold stationLength
    split <;> exact Real.sqrt_nonneg _
  unfold edgeExpense
  exact add_nonneg (add_nonneg (mul_nonneg hp hc) (mul_nonneg hl hh))
    (mul_nonneg hl (by positivity))

theorem stationBase (t : ℕ) (hpos : 0 < s) (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hc : 0 ≤ C) (hh : 0 ≤ H) :
    0 ≤ (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
    stationEdgeNonneg hpos hU hs hc hh i)

theorem stationBaseSaving (t : ℕ) (hpos : 0 < s) (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hg : γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2) :
    0 ≤ (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) +
      γ / 2) := by
  rw [mul_add]
  have hγ := (stationSlack hU hs hg).1
  exact add_nonneg (stationBase t hpos hU hs hc hh) (by positivity)

end Q484.Spectral
