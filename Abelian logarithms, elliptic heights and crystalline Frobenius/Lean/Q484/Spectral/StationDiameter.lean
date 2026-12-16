import Q484.Spectral.StationEmbedding

namespace Q484.Spectral

variable {s : ℕ} {U : ℝ}

private theorem station_in_diamond (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (i : ChainSites s) :
    let p := chainPosition s U i
    0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 1 := by
  cases i with
  | inl j => fin_cases j <;> norm_num [chainPosition]
  | inr i =>
    obtain ⟨_, _, hb, _, _⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsize
    obtain ⟨hx, _, hx'⟩ := hb i.val i.isLt
    have hp : 0 < U := by linarith
    have hpow : 2 ≤ U ^ 20 := by
      exact le_trans (by linarith : 2 ≤ U)
        (le_self_pow₀ (by linarith : 1 ≤ U) (by decide))
    have hscale : 2 * (U ^ 20)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < U ^ 20), one_mul]
      exact hpow
    have hy := mul_le_of_le_one_left hx hscale
    simp only [chainPosition, stationPoint]
    exact ⟨mul_nonneg (by positivity) hx, hy, by linarith⟩

theorem chainPosition_length_le (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (i j : ChainSites s) :
    cartesianLength (chainPosition s U i) (chainPosition s U j) ≤ 1 := by
  obtain ⟨hi, hi', hi''⟩ := station_in_diamond hs hu hsize i
  obtain ⟨hj, hj', hj''⟩ := station_in_diamond hs hu hsize j
  unfold cartesianLength
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one, ?_⟩
  generalize (chainPosition s U i).1 = x at *
  generalize (chainPosition s U i).2 = y at *
  generalize (chainPosition s U j).1 = u at *
  generalize (chainPosition s U j).2 = v at *
  have h₁ : (x - u + (y - v)) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h₂ : (x - u - (y - v)) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  linarith

theorem stationDiameter (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U) :
    sSup (Set.range fun ij : ChainSites s × ChainSites s =>
      cartesianLength (chainPosition s U ij.1) (chainPosition s U ij.2)) = 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨(.inl 0, .inl 1), by norm_num [chainPosition, cartesianLength]⟩
  · rintro _ ⟨⟨i,j⟩, rfl⟩
    exact chainPosition_length_le hs hu hsize i j

end Q484.Spectral
