import Q484.Criterion.CorrectedFrob
import Q484.Criterion.ConjugatePlaces

namespace Q484.Criterion

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Representatives need not be disjoint from their conjugates, so real
embeddings are allowed. The target subspace can vary with the embedding. -/
theorem conjugate_kernel_samples [Fintype I] (good rep : I → Prop)
    [DecidablePred good] (bar : I → I) (inv : Function.Involutive bar)
    (cover : ∀ i, good i → rep i ∨ rep (bar i))
    (stable : ∀ i, good i → good (bar i))
    (J : E → E) (iso : Isometry J) (X : I → E)
    (conjX : ∀ i, X (bar i) = J (X i))
    (W : I → Submodule ℂ E)
    (conjW : ∀ i x, x ∈ W i → J x ∈ W (bar i))
    {δ : ℝ} (close : ∀ i, good i → rep i → ∃ y ∈ W i, ‖X i - y‖ ≤ δ) :
    ∃ Y : I → E, (∀ i, Y i ∈ W i) ∧
      ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ := by
  classical
  have hall (i : I) : ∃ y ∈ W i, good i → ‖X i - y‖ ≤ δ := by
    by_cases hi : good i
    · rcases cover i hi with h | h
      · obtain ⟨y, hy, he⟩ := close i hi h
        exact ⟨y, hy, fun _ => he⟩
      obtain ⟨y, hy, he⟩ := close (bar i) (stable i hi) h
      have hm := conjW (bar i) y hy
      have hx := conjX (bar i)
      rw [inv i] at hm hx
      refine ⟨J y, hm, fun _ => ?_⟩
      rw [hx, ← dist_eq_norm, iso.dist_eq, dist_eq_norm]
      exact he
    exact ⟨0, (W i).zero_mem, fun h => (hi h).elim⟩
  choose Y hm he using hall
  exact ⟨Y, hm, fun i hi => he i (Finset.mem_filter.mp hi).2⟩

/-- Extend the site identity to the second embedding at each complex place.
The assumption on scalar embeddings is pointwise on the coefficient field. -/
theorem conjugate_sample_sites {F U V : Type} [Field F] [NumberField F]
    (rep : (F →ₐ[ℚ] ℂ) → Prop) (bar : (F →ₐ[ℚ] ℂ) → (F →ₐ[ℚ] ℂ))
    (cover : ∀ σ, rep σ ∨ rep (bar σ))
    (conjEmb : ∀ σ a, bar σ a = star (σ a))
    (X : (F →ₐ[ℚ] ℂ) → E) (coord : U → V → E →L[ℂ] ℂ)
    (conjX : ∀ σ u v, coord u v (X (bar σ)) = star (coord u v (X σ)))
    (t : ℕ) (A : ((Fin t → U) × (Fin t → V)) → F)
    (site : ∀ σ, rep σ → ∀ r c,
      σ (A (r,c)) = ∏ k : Fin t, coord (r k) (c k) (X σ)) :
    ∀ (σ : F →ₐ[ℚ] ℂ) r c, σ (A (r,c)) =
      ∏ k : Fin t, coord (r k) (c k) (X σ) := by
  intro σ r c
  rcases cover σ with h | h
  · exact site σ h r c
  have he := congrArg (star : ℂ → ℂ) (site (bar σ) h r c)
  simpa only [conjEmb, conjX, star_prod, star_star] using he

theorem saturated_kernel_samples {F : Type} [Field F] [NumberField F]
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred (saturatedGood good)]
    (J : E → E) (iso : Isometry J) (X : (F →ₐ[ℚ] ℂ) → E)
    (conjX : ∀ σ, X (conjEmbedding σ) = J (X σ))
    (W : (F →ₐ[ℚ] ℂ) → Submodule ℂ E)
    (conjW : ∀ σ x, x ∈ W σ → J x ∈ W (conjEmbedding σ))
    {δ : ℝ} (close : ∀ σ, good σ → ∃ y ∈ W σ, ‖X σ - y‖ ≤ δ) :
    ∃ Y : (F →ₐ[ℚ] ℂ) → E, (∀ σ, Y σ ∈ W σ) ∧
      ∀ σ ∈ Finset.univ.filter (saturatedGood good), ‖X σ - Y σ‖ ≤ δ := by
  refine conjugate_kernel_samples (saturatedGood good) good conjEmbedding
    (conjEmbedding_involutive F) (fun _ h => h) ?_ J iso X conjX W conjW
    (fun σ _ => close σ)
  intro σ h
  unfold saturatedGood at h ⊢
  have hσ : conjEmbedding (conjEmbedding σ) = σ := conjEmbedding_involutive F σ
  rw [hσ]
  exact Or.symm h

end Q484.Criterion
