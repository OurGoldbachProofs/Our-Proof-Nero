import Mathlib

namespace Q484.Readout

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The comparison map in lines 223–232, in the chosen tangent basis. -/
def periodComparison (Ω : Matrix ι ι K) (b : ι → K)
    (z : K × (ι → K) × Matrix ι ι K) : K × (ι → K) × Matrix ι ι K :=
  (z.1, z.1 • b + Ω *ᵥ z.2.1, Ω * z.2.2)

theorem period_mul_scaled_inverse (Ω : Matrix ι ι K) (τ : K) (hΩ : IsUnit Ω.det) :
    Ω * (τ • Ω⁻¹) = τ • (1 : Matrix ι ι K) := by
  rw [Matrix.mul_smul, Matrix.mul_nonsing_inv Ω hΩ]

theorem periodComparison_readout (Ω : Matrix ι ι K) (b : ι → K) (τ : K)
    (hΩ : IsUnit Ω.det) :
    periodComparison Ω b (τ, -((τ • Ω⁻¹) *ᵥ b), τ • Ω⁻¹) =
      (τ, 0, τ • (1 : Matrix ι ι K)) := by
  change (τ, τ • b + Ω *ᵥ (-((τ • Ω⁻¹) *ᵥ b)), Ω * (τ • Ω⁻¹)) = _
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, period_mul_scaled_inverse Ω τ hΩ,
    Matrix.smul_mulVec, Matrix.one_mulVec, add_neg_cancel]

theorem period_det_isUnit (Ω : Matrix ι ι K) (τ : K) (hΩ : IsUnit Ω.det) (hτ : τ ≠ 0) :
    IsUnit (τ • Ω⁻¹).det := by
  have h := congrArg Matrix.det (period_mul_scaled_inverse Ω τ hΩ)
  rw [Matrix.det_mul, Matrix.det_smul (1 : Matrix ι ι K), Matrix.det_one, mul_one] at h
  exact isUnit_iff_ne_zero.mpr fun he => (pow_ne_zero (Fintype.card ι) hτ)
    (h.symm.trans (by rw [he, mul_zero]))

end Q484.Readout
