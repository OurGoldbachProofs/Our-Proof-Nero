import Q484.Criterion.OriginalApprox
import Q484.Spectral.PowerPrecision
import Q484.Spectral.PowerTraceError
import Q484.Spectral.Identity

namespace Q484.Upper

open Q484.Spectral Q484.Criterion
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]

def powerArray (A : ι → K) (t : ℕ) (j : Fin t → ι) : K := ∏ k, A (j k)

theorem embeddedPower (A : ι → K) (t : ℕ) (σ : K →ₐ[ℚ] ℂ) :
    embeddedArray (powerArray A t) σ = powerVector (fun i => σ (A i)) t := by
  ext j : 1
  simp [embeddedArray, powerArray, powerVector, arrayPower]

theorem embeddedPower_bound (A : ι → K) (t : ℕ) (σ : K →ₐ[ℚ] ℂ)
    {M : ℝ} (h : arrayNorm (fun i => σ (A i)) ≤ M) :
    ‖embeddedArray (powerArray A t) σ‖ ≤ M ^ t := by
  rw [embeddedPower]
  exact (tracePower_norm (fun i => σ (A i)) t).trans_le
    (pow_le_pow_left₀ (arrayNorm_nonneg _) h _)

abbrev Entry (s d : ℕ) := (Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)

noncomputable def identityEntry (s d : ℕ) (i : Entry s d) : ℂ :=
  if (∀ j, i.1 j = i.1 0) ∧ (∀ j, i.2 j = i.2 0) then 1 else 0

theorem identityEntry_power (s d t : ℕ) :
    powerVector (identityEntry s d) t = traceVector (identityPower s d t) := by
  ext x : 1
  change (∏ k, identityEntry s d (x k)) = (identityPower s d t x : ℂ)
  unfold identityPower
  split
  · rename_i h
    rw [Finset.prod_eq_one (fun k _ => show identityEntry s d (x k) = 1 from if_pos (h k))]
    simp
  · rename_i h
    obtain ⟨k,hk⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)
      (show identityEntry s d (x k) = 0 from if_neg hk)]
    simp

theorem realProjection_bound {J : Type} [Fintype J] (Y : J → ℝ) (X : J → ℂ) :
    ‖traceVector Y - traceVector (fun i => (X i).re)‖ ≤
      ‖(WithLp.toLp 2 X : EuclideanSpace ℂ J) - traceVector Y‖ := by
  rw [norm_sub_rev, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖((X i).re : ℂ) - (Y i : ℂ)‖ ≤ ‖X i - (Y i : ℂ)‖
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa using Complex.abs_re_le_norm (X i - (Y i : ℂ))

/-- Distinguished real-part error after powering, using the absolute error
at the original array and a shared upper bound for the two norms. -/
theorem realPower_error {s d : ℕ} (A : Entry s d → K) (t : ℕ) (σ : K →ₐ[ℚ] ℂ)
    {M ε : ℝ} (hA : arrayNorm (fun i => σ (A i)) ≤ M)
    (hI : arrayNorm (identityEntry s d) ≤ M)
    (h : arrayNorm ((fun i => σ (A i)) - identityEntry s d) ≤ ε) :
    ‖traceVector (identityPower s d t) -
      traceVector (fun j => (σ (powerArray A t j)).re)‖ ≤ (t : ℝ) * M ^ (t-1) * ε := by
  refine (realProjection_bound (identityPower s d t) (fun j => σ (powerArray A t j))).trans ?_
  change ‖embeddedArray (powerArray A t) σ - traceVector (identityPower s d t)‖ ≤ _
  rw [embeddedPower, ← identityEntry_power]
  exact tracePower_sub _ _ t M ε hA hI h

/-- The same slack of one used for the models also controls the identity.
The comparison hypothesis keeps the relative error of the manuscript. -/
theorem realPower_relative {s d : ℕ} (A : Entry s d → K) (t : ℕ) (σ : K →ₐ[ℚ] ℂ)
    {M ρ : ℝ} (hA : arrayNorm (fun i => σ (A i)) + 1 ≤ M)
    (hsmall : ρ * arrayNorm (identityEntry s d) ≤ 1)
    (h : arrayNorm ((fun i => σ (A i)) - identityEntry s d) ≤
      ρ * arrayNorm (identityEntry s d)) :
    ‖traceVector (identityPower s d t) -
      traceVector (fun j => (σ (powerArray A t j)).re)‖ ≤
      (t : ℝ) * M ^ (t-1) * (ρ * arrayNorm (identityEntry s d)) := by
  refine realPower_error A t σ (by linarith only [hA]) ?_ h
  let T := fun i => σ (A i)
  have rev : arrayNorm (identityEntry s d - T) = arrayNorm (T - identityEntry s d) := by
    unfold arrayNorm arraySq
    simp only [Pi.sub_apply, norm_sub_rev (identityEntry s d _) (T _)]
  have bound := arrayNorm_add_le T (identityEntry s d - T)
  rw [show T + (identityEntry s d - T) = identityEntry s d by abel, rev] at bound
  exact bound.trans ((add_le_add (le_refl _) (h.trans hsmall)).trans hA)

end Q484.Upper
