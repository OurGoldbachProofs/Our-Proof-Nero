import Q484.Spectral.GlobalTraceError
import Q484.Spectral.PowerError

namespace Q484.Spectral

open scoped Classical
noncomputable section

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

def tracePower (T : ι → ℂ) (t : ℕ) : EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 (arrayPower T t)

theorem tracePower_norm (T : ι → ℂ) (t : ℕ) :
    ‖tracePower T t‖ = arrayNorm T ^ t := by
  rw [← arrayNorm_power, EuclideanSpace.norm_eq]
  rfl

theorem tracePower_sub (T Z : ι → ℂ) (t : ℕ) (M ε : ℝ)
    (hT : arrayNorm T ≤ M) (hZ : arrayNorm Z ≤ M) (h : arrayNorm (T-Z) ≤ ε) :
    ‖tracePower T t - tracePower Z t‖ ≤ (t : ℝ) * M ^ (t-1) * ε := by
  have eq : ‖tracePower T t - tracePower Z t‖ =
      arrayNorm (arrayPower T t - arrayPower Z t) := by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [eq]
  refine (arrayNorm_power_sub T Z t).trans ?_
  have hm := (arrayNorm_nonneg T).trans hT
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((arrayNorm_nonneg T).trans (le_max_left _ _))
      (max_le hT hZ) _) (Nat.cast_nonneg _)) h (arrayNorm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm _))

/-- Case (1) with a number-field array and complex approximating chains.
Unselected powers are replaced by zero after taking the power, also at t=0. -/
theorem power_trace_error (a b : K →ₐ[ℚ] ℂ) (T : ι → K)
    (Z : (K →ₐ[ℚ] ℂ) → ι → ℂ) (ξ : K) (t : ℕ)
    (s : Finset (K →ₐ[ℚ] ℂ)) (Y : EuclideanSpace ℂ (Fin t → ι))
    (δ r R M ε : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hY : ‖Y - (1/2 : ℂ) • (tracePower (a ∘ T) t + tracePower (b ∘ T) t)‖ ≤ δ)
    (hsmall : ∀ i ∉ s, ‖i ξ - ((if i = a then (1/2 : ℂ) else 0) +
        (if i = b then (1/2 : ℂ) else 0))‖ ≤ r)
    (hT : ∀ i : K →ₐ[ℚ] ℂ, arrayNorm (i ∘ T) ≤ M)
    (ha : a ∉ s) (hb : b ∉ s)
    (hlarge : ∀ i ∈ s, ‖i ξ‖ ≤ R)
    (hZ : ∀ i ∈ s, arrayNorm (Z i) ≤ M)
    (happrox : ∀ i ∈ s, arrayNorm ((i ∘ T) - Z i) ≤ ε) :
    ‖Y - WithLp.toLp 2 (fun j : Fin t → ι =>
      (Algebra.trace ℚ K (ξ * ∏ k, T (j k)) : ℂ)) -
      (-(∑ i ∈ s, i ξ • tracePower (Z i) t))‖ ≤
      δ + (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) *
        (r * M ^ t + R * ((t : ℝ) * M ^ (t-1) * ε)) := by
  let A := fun i : K →ₐ[ℚ] ℂ => tracePower (i ∘ T) t
  let B := fun i => if i ∈ s then tracePower (Z i) t else 0
  have h := global_trace_error a b A B (fun i => i ξ) s Y δ r R (M^t)
    ((t : ℝ) * M ^ (t-1) * ε) hr hR (pow_nonneg hM _) (by positivity)
    hY hsmall (fun i hi => by simp [B, hi])
    (fun i _ => by
      unfold A
      rw [tracePower_norm]
      exact pow_le_pow_left₀ (arrayNorm_nonneg _) (hT i) _)
    ha hb hlarge (fun i hi => by
      simp only [B, ite_eq_left hi]
      exact tracePower_sub _ _ _ _ _ (hT i) (hZ i hi) (happrox i hi))
  have eq : (∑ i, i ξ • B i) = ∑ i ∈ s, i ξ • tracePower (Z i) t := by
    simp [B, smul_ite]
  rw [eq] at h
  rw [trace_array_euclidean ξ (fun j : Fin t → ι => ∏ k, T (j k))]
  simp only [map_prod]
  exact h

end
end Q484.Spectral
