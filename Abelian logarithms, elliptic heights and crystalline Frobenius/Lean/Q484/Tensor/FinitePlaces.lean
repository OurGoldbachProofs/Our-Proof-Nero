import Q484.Tensor.Comparison

namespace Q484.Tensor

open NumberField Module IsDedekindDomain

variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K]

-- Lines 828–831, in the ideal-theoretic normalization of local degrees.
theorem finite_ef_sum (K : Type*) [Field K] [NumberField K] [Algebra F K]
    (p : Ideal ℤ) [p.IsMaximal] (v : Ideal (𝓞 F)) [v.IsMaximal] [v.LiesOver p]
    (hv : v ≠ ⊥) :
    (∑ w ∈ primesOverFinset v (𝓞 K), p.ramificationIdx' w * p.inertiaDeg' w) =
      (p.ramificationIdx' v * p.inertiaDeg' v) * finrank F K := by
  rw [← Ideal.sum_ramification_inertia (𝓞 K) F K hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hw₁, hw₂⟩ := (mem_primesOverFinset_iff hv (𝓞 K)).mp hw
  haveI : w.IsPrime := hw₁
  haveI : w.LiesOver v := hw₂
  rw [Ideal.ramificationIdx'_algebra_tower' p v w, Ideal.inertiaDeg'_algebra_tower p v w]
  ring

theorem finite_ef_weight_cross (K : Type*) [Field K] [NumberField K] [Algebra F K]
    (p : Ideal ℤ) [p.IsMaximal] (v : Ideal (𝓞 F)) [v.IsMaximal] [v.LiesOver p]
    (hv : v ≠ ⊥) :
    (∑ w ∈ primesOverFinset v (𝓞 K), ((p.ramificationIdx' w * p.inertiaDeg' w : ℕ) : ℝ)) *
      (finrank ℚ F : ℝ) =
      ((p.ramificationIdx' v * p.inertiaDeg' v : ℕ) : ℝ) * (finrank ℚ K : ℝ) := by
  rw [← Nat.cast_sum, finite_ef_sum K p v hv, ← finrank_mul_finrank ℚ F K]
  push_cast
  ring

theorem finite_ef_weight (K : Type*) [Field K] [NumberField K] [Algebra F K]
    (p : Ideal ℤ) [p.IsMaximal] (v : Ideal (𝓞 F)) [v.IsMaximal] [v.LiesOver p]
    (hv : v ≠ ⊥) :
    (∑ w ∈ primesOverFinset v (𝓞 K), ((p.ramificationIdx' w * p.inertiaDeg' w : ℕ) : ℝ) /
      (finrank ℚ K : ℝ)) =
      ((p.ramificationIdx' v * p.inertiaDeg' v : ℕ) : ℝ) / (finrank ℚ F : ℝ) := by
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hb : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  rw [← Finset.sum_div, div_eq_div_iff hd.ne' hb.ne']
  exact finite_ef_weight_cross K p v hv

theorem finite_sample_weight_gt (K : Type*) [Field K] [NumberField K] [Algebra F K]
    (p : Ideal ℤ) [p.IsMaximal] (v : Ideal (𝓞 F)) [v.IsMaximal] [v.LiesOver p]
    (hv : v ≠ ⊥) (δ : ℝ)
    (hsmall : δ * (finrank ℚ F : ℝ) < ((p.ramificationIdx' v * p.inertiaDeg' v : ℕ) : ℝ)) :
    δ < ∑ w ∈ primesOverFinset v (𝓞 K), ((p.ramificationIdx' w * p.inertiaDeg' w : ℕ) : ℝ) /
      (finrank ℚ K : ℝ) := by
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hb : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  exact sample_weight_gt (primesOverFinset v (𝓞 K))
    (fun w => ((p.ramificationIdx' w * p.inertiaDeg' w : ℕ) : ℝ))
    _ _ _ δ hd hb (finite_ef_weight_cross K p v hv) hsmall

end Q484.Tensor
