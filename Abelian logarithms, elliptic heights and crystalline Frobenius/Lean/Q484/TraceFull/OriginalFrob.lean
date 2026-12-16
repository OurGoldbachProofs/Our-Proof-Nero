import Q484.TraceFull.OriginalError

namespace Q484.TraceFull
open Q484.Criterion Q484.Spectral

theorem original_coordinate {J : Type} [Fintype J] (X : EuclideanSpace ℂ J) (j : J) :
    ‖X j‖ ≤ ‖X‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (X j))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖X i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Input at the distinguished place is a relative Frobenius error
on the unpowered matrix. -/
theorem original_frob {F U V : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] (t : ℕ) (M : Matrix U V F)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (hA : ∀ j, A j = ∏ k, M (j.1 k) (j.2 k))
    (σ₀ : F →ₐ[ℚ] ℂ) (D : Matrix U V ℝ)
    (Y : ((Fin t → U) × (Fin t → V)) → ℝ)
    (hY : ∀ j, Y j = ∏ k, D (j.1 k) (j.2 k))
    (hD : ∀ u v, ‖(D u v : ℂ)‖ ≤ 1)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx : ∀ σ i j, X σ (i,j) = σ (M i j))
    (Z : EuclideanSpace ℂ (U × V)) (hz : ∀ i j, Z (i,j) = (D i j : ℂ))
    {B ε : ℝ} (hB : 1 ≤ B) (he : 0 ≤ ε)
    (size : ∀ σ, ‖X σ‖ ≤ B) (err : ‖X σ₀ - Z‖ ≤ ε * ‖Z‖) :
    ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * (ε * ‖Z‖) * (1 + ε * ‖Z‖) ^ t) ∧
    ∀ σ, ‖embeddedArray A σ‖ ≤
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * B ^ t := by
  refine original_real_bounds t M A hA σ₀ D Y hY hD hB
    (mul_nonneg he (norm_nonneg Z)) ?_ ?_
  · intro σ i j
    rw [← hx]
    exact (original_coordinate (X σ) (i,j)).trans (size σ)
  · intro i j
    rw [norm_sub_rev, ← hx, ← hz]
    exact (original_coordinate (X σ₀ - Z) (i,j)).trans err

end Q484.TraceFull
