import Mathlib

namespace Q484.Tensor
open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

theorem envelopeVal (p : HeightOneSpectrum (𝓞 K)) (x : K) (f : FinitePlace K → ℝ)
    (hx : x ≠ 0) (h : ∀ v : FinitePlace K, v x ≤ Real.exp (f v)) :
    WithZero.log (p.valuation K x) ≤
      (⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊ : ℤ) := by
  have hn : 1 < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have hm := h (FinitePlace.mk p)
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((p.valuation K).ne_zero_iff.mpr hx)] at hm
  push_cast at hm
  have hlog := Real.log_le_log (by positivity) hm
  rw [Real.log_zpow, Real.log_exp] at hlog
  by_cases hp : 0 ≤ WithZero.log (p.valuation K x)
  · have h₁ := (le_div_iff₀ (Real.log_pos hn)).mpr hlog
    have h₂ : ((WithZero.log (p.valuation K x)).toNat : ℝ) ≤
        f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
      exact h₁
    have h₃ := Int.ofNat_le.mpr (Nat.le_floor h₂)
    rwa [Int.toNat_of_nonneg hp] at h₃
  · exact (le_of_not_ge hp).trans (Int.natCast_nonneg _)

theorem envelopeVal_le (p : HeightOneSpectrum (𝓞 K)) (x : K) (f : FinitePlace K → ℝ)
    (h : ∀ v : FinitePlace K, v x ≤ Real.exp (f v)) :
    p.valuation K x ≤ WithZero.exp
      (⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊ : ℤ) := by
  by_cases hx : x = 0
  · subst x
    rw [map_zero]
    exact zero_le
  · simpa only [WithZero.exp_log ((p.valuation K).ne_zero_iff.mpr hx)] using
      (WithZero.exp_le_exp.mpr (envelopeVal p x f hx h))

theorem envelopeVal_cost (p : HeightOneSpectrum (𝓞 K)) (f : FinitePlace K → ℝ)
    (hf : ∀ v, 0 ≤ f v) :
    (⌊f (FinitePlace.mk p) / Real.log (Ideal.absNorm p.asIdeal : ℝ)⌋₊ : ℝ) *
      Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ f (FinitePlace.mk p) := by
  have hn : 1 < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  exact (le_div_iff₀ (Real.log_pos hn)).mp
    (Nat.floor_le (div_nonneg (hf _) (Real.log_pos hn).le))

end Q484.Tensor


