import Q484.TraceFull.OriginalError

namespace Q484.TraceComplex
open Q484.Criterion

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- At good complex places the original trace contribution is retained
exactly. Only the remaining embeddings require a coefficient bound. -/
theorem split_trace (ξ : F) (A : J → F) (σ₀ : F →ₐ[ℚ] ℂ)
    (hne : conjEmbedding σ₀ ≠ σ₀)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (stable : ∀ σ, good σ → good (conjEmbedding σ)) (hbad : ¬good σ₀)
    (q : ℕ) {M : ℝ}
    (center : ∀ σ : F →ₐ[ℚ] ℂ, ¬good σ →
      ‖σ ξ - originalCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℤ)))
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ‖rawVector ξ A - traceVector (fun j => (σ₀ (A j)).re) -
      ∑ σ ∈ Finset.univ.filter good, σ ξ • embeddedArray A σ‖ ≤
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  classical
  have hm : 0 ≤ M := (norm_nonneg _).trans (size σ₀)
  rw [← originalCenter_sum A σ₀ hne,
    rawVector_embedding_sum ξ A (embeddedArray A) (fun _ _ => rfl),
    Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, (2 : ℝ) ^ (-(q : ℤ)) * M := by
      apply Finset.sum_le_sum
      intro σ _
      by_cases hg : good σ
      · have h₀ : σ ≠ σ₀ := fun h => hbad (h ▸ hg)
        have h₁ : σ ≠ conjEmbedding σ₀ := by
          intro h
          have hc := stable σ hg
          rw [h, conjEmbedding_twice] at hc
          exact hbad hc
        rw [if_pos hg, show originalCenter σ₀ σ = 0 by simp [originalCenter, h₀, h₁],
          zero_smul, sub_zero, sub_self, norm_zero]
        positivity
      · rw [if_neg hg, sub_zero, ← sub_smul, norm_smul]
        exact mul_le_mul (center σ hg) (size σ) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

end Q484.TraceComplex
