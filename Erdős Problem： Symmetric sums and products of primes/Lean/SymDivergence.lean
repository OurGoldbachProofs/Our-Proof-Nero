import SymMain
import SymStationaryRectangle
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace SymPrime

theorem rectangle_expectation {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ))
    (r : ℕ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin r → ℝ, (∀ i, a i < b i) →
    (∑' n : {f : Fin r → ℕ // StrictMono f ∧ ∀ i, 0 < f i},
      (μ : Measure Ω) {ω | ∀ i, ω (n.val i) ∈ Set.Ioo (a i) (b i)}) ≤
      ENNReal.ofReal (K * ∏ i, (b i - a i)) :=
  rectangle_sieve finite_sieve hφ hμ r hr

theorem diverges {R : Set ℕ} {ω : Ω} {σ : ℝ} (h : ∀ B, ¬ bad R σ B ω) :
    Tendsto (fun N : ℕ => ∑ i ∈ (Finset.Icc 1 N).filter
      (fun i => i ∈ R ∧ 0 < σ * (ω (i:ℤ) + ω (-(i:ℤ)))), (i:ℝ)⁻¹) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  specialize h B
  unfold bad at h
  push Not at h
  obtain ⟨m,hm⟩ := h
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hn)
  · intros; positivity

theorem divergent_signs {P : Measure Ω} [IsProbabilityMeasure P]
    (inv : MeasurePreserving (shift 1) P P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P) (hs : Sieve P)
    {R : Set ℕ} (hr : Bohr R) :
    ∀ᵐ ω ∂P, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun N : ℕ => ∑ i ∈ (Finset.Icc 1 N).filter
        (fun i => i ∈ R ∧ 0 < σ * (ω (i:ℤ) + ω (-(i:ℤ)))), (i:ℝ)⁻¹) atTop atTop := by
  filter_upwards [stationary_oscillation inv mon hi hs hr] with ω hw σ sg
  apply diverges
  intro B
  rcases sg with rfl|rfl
  · exact (hw B).1
  · exact (hw B).2

#print axioms rectangle_expectation
#print axioms divergent_signs
end SymPrime
