import Q484.TraceFull.Original
import Q484.Criterion.GainWitness

namespace Q484.TraceFull
open NumberField Module Q484.Readout Q484.Criterion Q484.Local Q484.Smooth
open Q484.Spectral Q484.Upper
open scoped NumberField

variable {F U V : Type} [Field F] [NumberField F]

/-- At places above p the exponent is the ramification index times
the integer part of (P/3)/log₂ p. The loss from the floor is charged
against the selected local degree weight. -/
theorem original_prime_data (p : ℕ) [Fact p.Prime] (q t : ℕ)
    (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (hn : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (P H w : ℝ) (hp : Real.logb 2 p ≤ P / 3)
    (hw : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ F : ℝ))
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      2 * q + t * (H / Real.log 2) ≤ w * (P / 3 - Real.logb 2 p)) :
    ∃ (e : Ideal (𝓞 F) → ℕ) (b : ↥places → 𝓞 F),
      (∀ v, b v ∈ v.val ^ e v.val) ∧
      (∀ v, 1 ≤ ‖embed v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ (P / 3)) ∧
      discCost (enlargedIdeal q places e) + t * (H / Real.log 2) ≤ -(q : ℝ) := by
  have hlog : 0 ≤ Real.logb 2 p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
    (Real.log_nonneg (by norm_num))
  obtain ⟨b,hb,hP⟩ := gainWitness p places (P / 3) (hlog.trans hp) K embed
    (fun v => gainWitness_mem p v.val) hnorm
  refine ⟨fun v => (Ideal.span {(p : ℤ)}).ramificationIdx' v *
    ⌊(P / 3) / Real.logb 2 p⌋₊, b, hb, hP, ?_⟩
  have hgain := (budget.trans (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hp))).trans
    (prime_gain_cut places (P / 3) hs hover)
  rw [enlargedIdeal_discCost q places _ hn]
  linarith only [hgain]

end Q484.TraceFull
