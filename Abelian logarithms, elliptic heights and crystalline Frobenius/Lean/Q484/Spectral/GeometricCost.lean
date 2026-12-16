import Q484.Spectral.IdealCost
import Q484.Spectral.Path
import Q484.Spectral.SelectorChain
import Q484.Spectral.Geometry

namespace Q484.Spectral
open Real

noncomputable def idealStation (η x : ℝ) : ℝ :=
  (1 + sqrt (x^2 + (2 * η * x)^2) + sqrt ((1 - x)^2 + (2 * η * x)^2)) / 2

theorem idealStationSum (x : ℕ → ℝ) (n : ℕ) (η γ d u : ℝ)
    (hg : γ = (sqrt (1 + 4 * η^2) - 1) / 2)
    (hx : ∀ i < n, 0 ≤ x (i+1) ∧ 1/2 - u ≤ x (i+1) ∧ x (i+1) ≤ 1/2) :
    (1 + γ) * n + d - 4 * γ * u * n ≤
      (∑ i ∈ Finset.range n, idealStation η (x (i+1))) + d := by
  have he : ∑ _i ∈ Finset.range n, (1 + γ - 4 * γ * u) ≤
      ∑ i ∈ Finset.range n, idealStation η (x (i+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hp, hl, hr⟩ := hx i (Finset.mem_range.mp hi)
    exact stationHalfPerimeterLower hp hl hr hg
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  linarith only [he]

set_option maxRecDepth 4096 in
theorem stationSlack {U γ : ℝ} {n : ℕ} (hU : 8 ≤ U) (hn : (n : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2) :
    0 ≤ γ ∧ (U ^ 100)⁻¹ + (1 + 2 * γ) * (U ^ 100)⁻¹ +
      4 * γ * (U ^ 3)⁻¹ * n ≤ γ / 2 := by
  have hu : 1 ≤ U := by linarith
  have hp : 0 < U := by linarith
  have hi : ((U ^ 20)⁻¹)^2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hu))
  have hl := pathExcessLower _ hi
  rw [← hg, inv_pow, ← pow_mul] at hl
  have hγ : 0 ≤ γ := le_trans (by positivity) hl
  have htop : γ ≤ 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * ((U ^ 20)⁻¹)^2 by positivity)
    rw [hg]
    nlinarith only [hs, hi]
  have h64 : 64 ≤ U^2 := by nlinarith
  have he : 64 * (U ^ 100)⁻¹ ≤ (U ^ (20 * 2 : ℕ))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h64 (by positivity : 0 ≤ U ^ (20 * 2 : ℕ))).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hu (by decide)
  have hd : 64 * (U ^ 3)⁻¹ * n ≤ 1 := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact (mul_le_mul h64 hn (by positivity) (by positivity)).trans_eq (pow_succ U 2).symm
  refine ⟨hγ, ?_⟩
  linarith only [he, hl, hγ, mul_le_mul_of_nonneg_left hd hγ,
    mul_le_mul_of_nonneg_right htop (by positivity : 0 ≤ (U ^ 100)⁻¹)]

/- Lines 4827–4863. The last identity edge is numbered n. -/
set_option maxRecDepth 4096 in
theorem geometricCostSaving (n : ℕ) (x cost a main corr : ℕ → ℝ) (U C H γ data : ℝ)
    (hU : 8 ≤ U) (hc : C ≤ U) (hn : (n : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (h0 : x 0 = 0) (hend : x n = 1 / 2)
    (hx : ∀ i < n, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hstep : ∀ i < n, (U ^ 4)⁻¹ ≤ x (i+1) - x i)
    (hlast : cost n ≤ stationProjection x n n * C + stationLength x (U ^ 20)⁻¹ n n * H)
    (ha : ∀ i < n, 0 ≤ a i)
    (hscale : ∀ i < n, a i ≤ 2 * stationLength x (U ^ 20)⁻¹ n i)
    (hm : ∀ i < n, main i ≤ stationProjection x n i * C + stationLength x (U ^ 20)⁻¹ n i * H)
    (hr : ∀ i < n, corr i ≤ stationLength x (U ^ 20)⁻¹ n i *
      (1 + C + H - 500 * (log U / log 2)) + 2 * (U ^ 20)⁻¹ * C)
    (hs : ∀ i < n, 0 < a i → exp (cost i * log 2 / a i) ≤
      exp (main i * log 2 / a i) + exp (corr i * log 2 / a i))
    (hz : ∀ i < n, a i = 0 → cost i ≤ max (main i) (corr i))
    (hdim : C + H ≤ (n : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (n : ℝ) - 2 * H) :
    ∑ i ∈ Finset.range (n+1), cost i ≤
      (∑ i ∈ Finset.range n, idealStation (U ^ 20)⁻¹ (x (i+1))) + data - γ / 2 := by
  have hp : 0 < U := by linarith
  have hmono : ∀ i < n, x i ≤ x (i+1) := fun i hi =>
    sub_nonneg.mp (le_trans (by positivity) (hstep i hi))
  have hb (i : ℕ) (hi : i < n) := stationLengthBounds hi (hmono i hi)
    (by
      have hn' : 0 ≤ x i := by
        cases i with
        | zero => exact h0.ge
        | succ j => exact (hx j (by omega)).1
      linarith only [hn', (hx i hi).2.2])
    (by positivity : 0 ≤ (U ^ 20)⁻¹)
  obtain ⟨hγ, hslack⟩ := stationSlack hU hn hg
  refine selectorChainCostSaving (Finset.range (n+1)) n cost (stationProjection x n)
    (stationLength x (U ^ 20)⁻¹ n) a main corr U C H γ n data _ _
    (by linarith) hc hlast (by rw [stationLengthLast _ hend]; positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (stationProjectionSum x n h0)
    (stationLengthSum x n _ γ h0 hend hmono hg) hγ hdim hgap
    (idealStationSum x n _ γ data _ hg hx) hslack
  all_goals
    intro i hi hne
    have hit := Finset.mem_range.mp hi
    have hlt : i < n := by omega
  · refine le_trans ?_ (hb i hlt).1
    simpa [stationProjection, hne] using hstep i hlt
  · exact (hb i hlt).1
  · exact (hb i hlt).2
  · exact ha i hlt
  · exact hscale i hlt
  · exact hm i hlt
  · exact hr i hlt
  · exact hs i hlt
  · exact hz i hlt

end Q484.Spectral
