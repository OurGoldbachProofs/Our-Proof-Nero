import Q484.Main.Dimension

namespace Q484.General
open Matrix Filter Topology Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem eventually_small_error {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((2:ℝ)^(n^5))⁻¹ < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  refine lt_of_le_of_lt ?_ hN
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  exact hn.trans (by simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ 5 by decide))

/-- Two fixed independent values can be approximated separately in the same
moving subspace. The threshold is uniform in the subspace. -/
theorem eventually_two_values {Z₁ Z₂ : κ → ℂ} (hi : LinearIndependent ℂ ![Z₁, Z₂]) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Submodule ℂ (κ → ℂ),
      Metric.infDist Z₁ (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      Metric.infDist Z₂ (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ finrank ℂ W := by
  let pair : (κ → ℂ) × (κ → ℂ) → Fin 2 → (κ → ℂ) := fun z => ![z.1, z.2]
  have hc : Continuous pair := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have h : ∀ᶠ z in 𝓝 (Z₁, Z₂), LinearIndependent ℂ (pair z) :=
    (hc.continuousAt (x := (Z₁, Z₂))).eventually (LinearIndependent.eventually hi)
  obtain ⟨δ, hp, hball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [eventually_small_error hp] with n hn
  intro W h₁ h₂
  obtain ⟨x, hx, dx⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp (h₁.trans_lt hn)
  obtain ⟨y, hy, dy⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp (h₂.trans_lt hn)
  have hxy : LinearIndependent ℂ (pair (x, y)) := by
    apply hball
    rw [Metric.mem_ball, dist_comm, Prod.dist_eq]
    exact max_lt dx dy
  have hmem (i : Fin 2) : pair (x, y) i ∈ W := by
    fin_cases i
    · exact hx
    · exact hy
  let u : Fin 2 → W := fun i => ⟨pair (x, y) i, hmem i⟩
  have hu : LinearIndependent ℂ u := LinearIndependent.of_comp W.subtype hxy
  simpa using hu.fintype_card_le_finrank

/-- Two stable operators give the same dimension bound from one marked value. -/
theorem eventually_two_images {h : κ → ℂ}
    (S₁ S₂ : (κ → ℂ) →L[ℂ] (κ → ℂ)) (hi : LinearIndependent ℂ ![S₁ h, S₂ h]) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Submodule ℂ (κ → ℂ),
      (∀ y ∈ W, S₁ y ∈ W) → (∀ y ∈ W, S₂ y ∈ W) →
      Metric.infDist h (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ finrank ℂ W := by
  obtain ⟨δ, hp, hdim⟩ := Q484.Main.two_images S₁ S₂ hi
  filter_upwards [eventually_small_error hp] with n hn
  intro W h₁ h₂ hd
  exact hdim W h₁ h₂ (hd.trans_lt hn)

end Q484.General
