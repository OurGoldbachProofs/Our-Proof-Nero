import Q484.Smooth.Kernel
import Q484.Smooth.Convolve

open MeasureTheory Finset

namespace Q484.Smooth

noncomputable def bitCharacter (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * (m : ℝ) * (Real.pi * x) : ℝ) : ℂ) * Complex.I)

theorem bitCharacter_norm (m : ℤ) (x : ℝ) : ‖bitCharacter m x‖ = 1 := by
  simp [bitCharacter, Complex.norm_exp]

theorem bitCharacter_sub (m : ℤ) (x t : ℝ) :
    bitCharacter m (x - t) = bitCharacter m x * bitCharacter m (-t) := by
  unfold bitCharacter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def halfWave (m : ℤ) (b : Bool) (t : ℝ) : ℂ :=
  bitCharacter m (-t) * (halfIndicator b t : ℂ)

theorem halfWave_norm_le (m : ℤ) (b : Bool) (t : ℝ) :
    ‖halfWave m b t‖ ≤ 1 := by
  rw [halfWave, norm_mul, bitCharacter_norm]
  rcases halfIndicator_cases b t with h | h <;> simp [h]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem halfWave_integrable (m : ℤ) (b : Bool) :
    Integrable (halfWave m b) μ := by
  have hc : Continuous (fun t : ℝ => bitCharacter m (-t)) := by
    unfold bitCharacter
    fun_prop
  have hm : Measurable (fun t : ℝ => (halfIndicator b t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (halfIndicator_measurable b)
  exact (integrable_const (μ := μ) (1 : ℝ)).mono'
    (hc.measurable.mul hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (halfWave_norm_le m b))

noncomputable def bitWeight (n k : ℕ) (D : ℝ) (b : Bool) : ℂ :=
  (kernelCoeff n k : ℂ) / (D : ℂ) * ∫ t, halfWave (kernelFreq n k) b t ∂μ

theorem shiftedHalf_expansion (n : ℕ) (D : ℝ) (b : Bool) (x : ℝ) :
    ((∫ t, (Real.cos (Real.pi * (x - t)) ^ (2 * n) / D) *
        halfIndicator b t ∂μ : ℝ) : ℂ) =
      ∑ k ∈ range (2 * n + 1), bitWeight μ n k D b * bitCharacter (kernelFreq n k) x := by
  have pointwise (t : ℝ) :
      (((Real.cos (Real.pi * (x - t)) ^ (2 * n) / D) * halfIndicator b t : ℝ) : ℂ) =
      ∑ k ∈ range (2 * n + 1), ((kernelCoeff n k : ℂ) / (D : ℂ) *
        bitCharacter (kernelFreq n k) x) * halfWave (kernelFreq n k) b t := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      cosKernel_expansion, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    have e := bitCharacter_sub (kernelFreq n k) x t
    unfold bitCharacter at e
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast] at e
    unfold halfWave bitCharacter
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    rw [e]
    ring
  rw [← integral_complex_ofReal]
  simp_rw [pointwise]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [integral_const_mul, bitWeight]
    ring
  · intro k _
    exact (halfWave_integrable μ (kernelFreq n k) b).const_mul _

theorem bitWeight_norm_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n k : ℕ) (D : ℝ) (b : Bool) (h : kernelCoeff n k ≤ D) :
    ‖bitWeight ν n k D b‖ ≤ 1 := by
  have hD := (kernelCoeff_nonneg n k).trans h
  have hq : ‖(kernelCoeff n k : ℂ) / (D : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (kernelCoeff_nonneg n k), abs_of_nonneg hD]
    rcases hD.eq_or_lt with e | e
    · simp [← e]
    · exact (div_le_one e).mpr h
  have hi : ‖∫ t, halfWave (kernelFreq n k) b t ∂ν‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have a := integral_mono (halfWave_integrable ν (kernelFreq n k) b).norm
      (integrable_const (μ := ν) (1 : ℝ)) (halfWave_norm_le (kernelFreq n k) b)
    simpa using a
  rw [bitWeight, norm_mul]
  exact mul_le_one₀ hq (norm_nonneg _) hi

end Q484.Smooth
