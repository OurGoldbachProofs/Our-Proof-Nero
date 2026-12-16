import Q484.Smooth.Round
import Q484.Smooth.Principal

namespace Q484.Smooth

open scoped NumberField
open Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- The distinguished square root of -1 is integral, independently of sign. -/
theorem gaussianUnit_integral (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I) :
    IsIntegral ℤ i := by
  have hs : i ^ 2 + 1 = 0 := by
    apply σ.injective
    rw [map_add, map_pow, map_one, map_zero, hi, Complex.I_sq, neg_add_cancel]
  refine ⟨X ^ 2 + C (1 : ℤ), monic_X_pow_add_C _ (by decide), ?_⟩
  simpa using hs

/-- The entire family of rounded entries in the original bases (lines 533–537)
uses one nonzero principal ideal, with normalized log norm exactly bits times log 2. -/
theorem gaussianDyadicRoundIdeal {ι : Type*} (σ : K →+* ℂ) (i : K)
    (hi : σ i = Complex.I) (bits : ℕ) (z : ι → ℂ) :
    ∃ (w : ι → K) (D : Ideal (𝓞 K)),
      D = Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (bits : ℝ) * Real.log 2 ∧
      ∀ j, IdealClears D (w j) ∧ ‖z j - σ (w j)‖ ≤ 2 / (2 : ℝ) ^ bits := by
  obtain ⟨w, a, b, hw⟩ := gaussianDyadicRoundFamily σ i hi bits z
  refine ⟨w, Ideal.span {(↑((2 : ℕ) ^ bits) : 𝓞 K)}, ?_,
    natCast_span_ne_bot (by positivity), ?_, ?_⟩
  · rfl
  · rw [normalizedLogNorm_natCast, Nat.cast_pow, Real.log_pow]
    norm_num
  · intro j
    refine ⟨idealClears_natCast ?_, (hw j).2⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, (hw j).1]
    let S := (integralClosure ℤ K).toSubring
    have hz (n : ℤ) : (n : K) ∈ S := by
      have h : n • (1 : K) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem n
      rwa [zsmul_eq_mul, mul_one] at h
    exact S.add_mem (hz _) (S.mul_mem
      (hz _) (gaussianUnit_integral σ i hi))

end Q484.Smooth



