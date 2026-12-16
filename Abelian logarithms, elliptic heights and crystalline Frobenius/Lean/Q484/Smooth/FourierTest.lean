import Q484.Smooth.Central
import Q484.Smooth.Normalize
import Q484.Smooth.Periodic

open MeasureTheory Finset

namespace Q484.Smooth

theorem cosineDensity_period_one (n : ℕ) : Function.Periodic (cosineDensity n) 1 := by
  intro t
  unfold cosineDensity
  rw [mul_add, mul_one, Real.cos_add_pi, pow_mul, neg_sq, pow_mul]

theorem cosineBitWeight_norm (n k : ℕ) (b : Bool) :
    ‖bitWeight centeredLength n k (cosineMass n) b‖ ≤ 1 := by
  apply bitWeight_norm_le
  exact (kernelCoeff_le_center n k).trans (kernel_integral_center n).ge

theorem cosineHalf_fourier (n : ℕ) (b : Bool) (x : ℝ) :
    (halfConvolution centeredLength (cosineDensity n) b x : ℂ) =
      ∑ k ∈ range (2*n+1), bitWeight centeredLength n k (cosineMass n) b *
        bitCharacter (kernelFreq n k) x := by
  have h : (∫ t, cosineDensity n (x - t) * halfIndicator b t ∂centeredLength) =
      halfConvolution centeredLength (cosineDensity n) b x :=
    halfConvolution_comm (cosineDensity_period_one n) b x
  rw [← h]
  exact shiftedHalf_expansion centeredLength n (cosineMass n) b x

theorem cosineBit_fourier (n j : ℕ) (b : Bool) :
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ∀ x : ℝ, (halfConvolution centeredLength (cosineDensity n) b (2^j * x) : ℂ) =
        ∑ k ∈ range (2*n+1), w k * bitCharacter (u k) x := by
  refine ⟨fun k => bitWeight centeredLength n k (cosineMass n) b,
    fun k => (2 : ℤ)^j * kernelFreq n k,
    fun k hk => ⟨cosineBitWeight_norm n k b, kernelFreq_scaled_le n k j hk⟩, ?_⟩
  intro x
  rw [cosineHalf_fourier]
  refine Finset.sum_congr rfl ?_
  intro k _
  congr 1
  unfold bitCharacter
  congr 1
  push_cast
  ring

end Q484.Smooth
