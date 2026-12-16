import Q484.General.Section
import Q484.Stopping.SectionComplex
import Q484.Stopping.SmallerBudget

namespace Q484.General
open Q484.Stopping Filter Module Topology

theorem eventual_section_rank {κ : Type} [Fintype κ]
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (compatible : ∀ x : κ → ℚ, φ x = 0 → Φ (fun i => (x i : ℂ)) = 0)
    (h : κ → ℂ) (S : (κ → ℂ) →L[ℂ] (κ → ℂ)) (hne : Φ (S h) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Set (κ → ℤ),
      (∀ x ∈ equationSpace ℂ F, S x ∈ equationSpace ℂ F) →
      Metric.infDist h (equationSpace ℂ F : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker φ : Submodule ℚ (κ → ℚ)) <
        finrank ℚ (equationSpace ℚ F) := by
  have hp : ∀ᶠ x in 𝓝 h, Φ (S x) ≠ 0 :=
    ((Φ.continuous.comp S.continuous).continuousAt (x := h)).eventually (eventually_ne_nhds hne)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  intro F hs hd
  have small : ((2:ℝ)^(n^5))⁻¹ < δ := by
    refine lt_of_le_of_lt ?_ hN
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact hn.trans (by simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ 5 by decide))
  obtain ⟨x,hx,hclose⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ F).zero_mem⟩).mp
    (hd.trans_lt small)
  exact section_dimension_complex F φ Φ.toLinearMap compatible
    ⟨S x,hs x hx,hball (Metric.mem_ball.mpr (by rwa [dist_comm]))⟩

end Q484.General
