import Q484.Criterion.GainWitness
import Q484.Tensor.FinitePlaces

namespace Q484.Criterion
open NumberField Module IsDedekindDomain

/-- The tower formula gives the gain on all prolongations of the chosen place.
The precision pays only one floor loss, measured over the fixed base field. -/
theorem towerGain {B F : Type} [Field B] [Field F] [NumberField B] [NumberField F]
    [Algebra B F] (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (w : Ideal (𝓞 B)) [w.IsMaximal] [w.LiesOver (Ideal.span {(p : ℤ)})] (hw : w ≠ ⊥)
    (s : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ s, v.IsMaximal)
    (ht : s = primesOverFinset w (𝓞 F))
    (P cost : ℝ) (hP : 0 ≤ P)
    (hcost : cost ≤ (((Ideal.span {(p : ℤ)}).ramificationIdx' w *
      (Ideal.span {(p : ℤ)}).inertiaDeg' w : ℕ) : ℝ) / (finrank ℚ B : ℝ) *
        (P - Real.logb 2 p))
    (K : ↥s → Type) [∀ v, NormedField (K v)] (τ : ∀ v, F →+* K v)
    (hnorm : ∀ v, ‖τ v (p : F)‖ = (p : ℝ)⁻¹) :
    ∃ (e : Ideal (𝓞 F) → ℕ) (b : ↥s → 𝓞 F), (∀ v, b v ∈ v.val ^ e v.val) ∧
      (∀ v, 1 ≤ ‖τ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ P) ∧
      cost ≤ (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
        (finrank ℚ F : ℝ) := by
  obtain ⟨b, hb, hsize⟩ := gainWitness p s P hP K τ (fun v => gainWitness_mem p v.val) hnorm
  refine ⟨fun v => (Ideal.span {(p : ℤ)}).ramificationIdx' v * ⌊P / Real.logb 2 p⌋₊,
    b, hb, hsize, ?_⟩
  have hover : ∀ v ∈ s, v.LiesOver (Ideal.span {(p : ℤ)}) := by
    intro v hv
    rw [ht] at hv
    letI : v.LiesOver w := ((mem_primesOverFinset_iff hw (𝓞 F)).mp hv).2
    exact Ideal.LiesOver.trans v w (Ideal.span {(p : ℤ)})
  apply le_trans _ (prime_gain_cut s P hs hover)
  rw [ht, Q484.Tensor.finite_ef_weight F (Ideal.span {(p : ℤ)}) w hw]
  exact hcost

end Q484.Criterion
