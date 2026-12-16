import Q484.Spectral.SweepAssembly
import Q484.Spectral.SweepNegligible

namespace Q484.Spectral
open Filter Topology Real
noncomputable section

/-- Select a cost-maximising pattern separately at each lattice scale.
The number of terminals can depend on the mesh but not on R. -/
def sweepOfPatterns (r : ℕ) (w M A L l u C δ T : ℝ) (ht : 0 ≤ T)
    (J : ℕ → Type) [∀ R, Fintype (J R)] [∀ R, Nonempty (J R)]
    (v localCost : ∀ R, J R → ℝ) (flux cost loss : ℕ → ℝ)
    (small : Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0))
    (mesh : ∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * w ≤ flux R + (R : ℝ)^(r+2) * (C*δ))
    (boundary : ∀ᶠ (R : ℕ) in atTop, flux R ≤ cost R + loss R)
    (count : ∀ᶠ (R : ℕ) in atTop, Fintype.card (J R) ≤ (R^3 + 1)^(3 * R^r))
    (valid : ∀ᶠ (R : ℕ) in atTop, ∀ j : J R, v R j ∈ Set.Icc (0:ℝ) 1 ∧ v R j ≤ l+u)
    (single : ∀ᶠ (R : ℕ) in atTop, ∀ j : J R, localCost R j ≤ (R : ℝ)^(r+2) *
        (M + (l+u)*A + L*patternEntropy (v R j) + C*δ))
    (total : ∀ᶠ (R : ℕ) in atTop, ∀ x : ℝ, (∀ j, localCost R j ≤ x) →
      cost R ≤ x + T * (log (Fintype.card (J R)) / log 2)) :
    SweepEstimates w M A L l u C δ := by
  classical
  have maxex (R : ℕ) : ∃ j : J R, ∀ i, localCost R i ≤ localCost R j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (localCost R) Finset.univ_nonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  choose k hk using maxex
  refine ⟨fun R => (R : ℝ)^(r+2), flux, cost, fun R => v R (k R),
    fun R => T * (log (((R : ℝ)^3 + 1)^(3 * R^r)) / log 2), loss, ?_, small,
    ?_, ?_, mesh, boundary, ?_⟩
  · have h := ((sweep_patterns_negligible r).div_const (log 2)).const_mul T
    simp only [zero_div, mul_zero] at h
    convert h using 1
    ext R
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with R hR
    positivity
  · filter_upwards [valid] with R hR
    exact hR (k R)
  · filter_upwards [count, single, total] with R hc hs ha
    refine (ha _ (hk R)).trans (add_le_add (hs _) ?_)
    apply mul_le_mul_of_nonneg_left _ ht
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    apply Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := J R))
    exact_mod_cast hc

end
end Q484.Spectral

