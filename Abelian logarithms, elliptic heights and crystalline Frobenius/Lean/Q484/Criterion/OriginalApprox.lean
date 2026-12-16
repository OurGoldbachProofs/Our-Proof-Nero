import Q484.Criterion.RawSelection
import Q484.Criterion.ConjugatePlaces

namespace Q484.Criterion

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

noncomputable def embeddedArray (A : J → F) (σ : F →ₐ[ℚ] ℂ) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => σ (A j))

noncomputable def originalCenter (σ₀ σ : F →ₐ[ℚ] ℂ) : ℂ := by
  classical
  exact if σ = σ₀ ∨ σ = conjEmbedding σ₀ then 1 / 2 else 0

omit [Fintype J] in
theorem originalCenter_sum (A : J → F) (σ₀ : F →ₐ[ℚ] ℂ)
    (hne : conjEmbedding σ₀ ≠ σ₀) :
    (∑ σ : F →ₐ[ℚ] ℂ, originalCenter σ₀ σ • embeddedArray A σ) =
      traceVector (fun j => (σ₀ (A j)).re) := by
  classical
  have split (σ : F →ₐ[ℚ] ℂ) :
      originalCenter σ₀ σ • embeddedArray A σ =
        (if σ = σ₀ then (1 / 2 : ℂ) • embeddedArray A σ₀ else 0) +
        (if σ = conjEmbedding σ₀ then (1 / 2 : ℂ) • embeddedArray A (conjEmbedding σ₀)
          else 0) := by
    by_cases h : σ = σ₀
    · subst σ
      simp [originalCenter, Ne.symm hne]
    by_cases h' : σ = conjEmbedding σ₀
    · subst σ
      simp [originalCenter, hne]
    simp [originalCenter, h, h']
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext j : 1
  change (1 / 2 : ℂ) * σ₀ (A j) + (1 / 2 : ℂ) * star (σ₀ (A j)) =
    ((σ₀ (A j)).re : ℂ)
  rw [← mul_add]
  change (1 / 2 : ℂ) * (σ₀ (A j) + starRingEnd ℂ (σ₀ (A j))) = _
  rw [Complex.add_conj]
  push_cast
  ring

/-- Case (2), lines 4717–4777. The radius is uniform over all embeddings.
M bounds the Frobenius norms of the already powered arrays. -/
theorem originalApprox (ξ : F) (A : J → F) (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ)
    (hne : conjEmbedding σ₀ ≠ σ₀) (q : ℕ) {δ M : ℝ}
    (center : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ ξ - originalCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℤ)))
    (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ‖traceVector Y - rawVector ξ A‖ ≤
      δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  classical
  refine (norm_sub_le_norm_sub_add_norm_sub _ (traceVector (fun j => (σ₀ (A j)).re)) _).trans
    (add_le_add realErr ?_)
  rw [norm_sub_rev, ← originalCenter_sum A σ₀ hne,
    rawVector_embedding_sum ξ A (embeddedArray A) (fun _ _ => rfl),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, (2 : ℝ) ^ (-(q : ℤ)) * M := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (center σ) (size σ) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype J] in
theorem rawVector_smul (ξ d : F) (A : J → F) :
    rawVector ξ (d • A) = rawVector (ξ * d) A := by
  ext j : 1
  simp [rawVector, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- A denominator-cleared array uses the original real approximation,
with the effective multiplier ξ d in the complex discs. -/
theorem originalApprox_scaled (ξ d : F) (A : J → F) (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ)
    (hne : conjEmbedding σ₀ ≠ σ₀) (q : ℕ) {δ M : ℝ}
    (center : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (ξ * d) - originalCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℤ)))
    (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ‖traceVector Y - rawVector ξ (d • A)‖ ≤
      δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  rw [rawVector_smul]
  exact originalApprox (ξ * d) A Y σ₀ hne q center realErr size

end Q484.Criterion
