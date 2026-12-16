import Q484.Smooth.WaveTransfer

namespace Q484.Criterion
open Q484.Smooth

set_option maxHeartbeats 800000 in
theorem rankWordBudget (x opBound scaleBound bound B₁ B α cap err : ℝ)
    (bits U₀ M T r k dim core steps : ℕ)
    (hop : 0 ≤ opBound) (hscale : 0 ≤ scaleBound) (hb : 0 ≤ bound)
    (hB₁ : 0 ≤ B₁) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α + 0))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((core:ℝ) * B₁)^(k * (3 * 2^k)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ cap →
    (dim : ℝ) * R * ((dim : ℝ)^(steps) *
      ((steps+1 : ℕ) : ℝ) * R^(steps)) * δ ≤ err →
    ∃ R δ coreBound : ℝ, 0 ≤ δ ∧
    ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ ≤ R ∧
    scaleBound * (2^M + 2 / (2 : ℝ)^bits) ≤ R ∧
    2^M + 2 / (2 : ℝ)^bits ≤ R ∧
    ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α + 0)) ≤ δ ∧
    0 ≤ R ∧ 0 ≤ coreBound ∧
    ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((core:ℝ) * B₁)^(k * (3 * 2^k))) ≤ coreBound ∧
    (dim : ℝ)^2 * bound * R * bound + coreBound ≤ cap ∧
    (dim : ℝ) * (bound * R) ≤ cap ∧
    (dim : ℝ) * (R * bound) ≤ cap ∧
    coreBound ≤ cap ∧
    (dim : ℝ) * R * ((dim : ℝ)^(steps) *
      ((steps+1 : ℕ) : ℝ) * R^(steps)) * δ ≤ err := by
  intro δ R coreBound hbudget htol
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hc : 0 ≤ coreBound := by unfold coreBound; positivity
  have hlin : 0 ≤ (dim : ℝ) * bound * R := by positivity
  have hquad : 0 ≤ (dim : ℝ)^2 * bound * R * bound := by positivity
  refine ⟨R, δ, coreBound, hd, ?_, ?_, ?_, le_rfl, hR, hc, le_rfl, ?_, ?_, ?_, ?_, htol⟩
  · unfold R
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  · unfold R
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left (by positivity)
  · unfold R
    exact le_add_of_nonneg_left (by positivity)
  all_goals linarith only [hbudget, hlin, hquad, hc, hR]

end Q484.Criterion
