import Q484.Main.Orbit

namespace Q484.Main
open Q484.Readout Matrix Filter Topology Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A whole neighbourhood of the marked tensor yields two independent
images. The neighbourhood is chosen before the moving subspace. -/
theorem two_images {x : E} (S T : E →L[ℂ] E)
    (hi : LinearIndependent ℂ ![S x, T x]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : Submodule ℂ E,
      (∀ y ∈ W, S y ∈ W) → (∀ y ∈ W, T y ∈ W) →
      Metric.infDist x (W : Set E) < δ → 2 ≤ finrank ℂ W := by
  let g : E → Fin 2 → E := fun y => ![S y, T y]
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact S.continuous
    · exact T.continuous
  have h : ∀ᶠ y in 𝓝 x, LinearIndependent ℂ (g y) :=
    (hc.continuousAt (x := x)).eventually (LinearIndependent.eventually hi)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδ, ?_⟩
  intro W hS hT hclose
  obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp hclose
  have hgy : LinearIndependent ℂ (g y) := hball (Metric.mem_ball.mpr (by rwa [dist_comm]))
  have hmem (i : Fin 2) : g y i ∈ W := by
    fin_cases i
    · exact hS y hy
    · exact hT y hy
  let u : Fin 2 → W := fun i => ⟨g y i, hmem i⟩
  have hu : LinearIndependent ℂ u := LinearIndependent.of_comp W.subtype hgy
  simpa using hu.fintype_card_le_finrank

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eventually_two_samples {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (b : ι → ℂ) (k : ℕ) {z z' : ι → ℂ} (hne : z ≠ z') :
    ∀ᶠ n : ℕ in atTop, ∀ W : Submodule ℂ (PowerSpace ι (k+1)),
      (∀ u : ι → ℂ, ∀ y ∈ W, tensorShear (k+1) u y ∈ W) →
      Metric.infDist (sample (k+1) τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ finrank ℂ W := by
  have hi := independent_samples (k := k) hτ hU hne
  rw [sample_eq_translate _ hτ U b z, sample_eq_translate _ hτ U b z'] at hi
  obtain ⟨δ, hp, h⟩ := two_images _ _ hi
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  intro W stable hclose
  apply h W (stable _) (stable _)
  refine hclose.trans_lt (lt_of_le_of_lt ?_ hN)
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  exact hn.trans (by simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ 5 by decide))
end Q484.Main
