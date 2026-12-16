import Q484.Criterion.RawApprox
import Q484.Criterion.SelectCorrected

namespace Q484.Criterion

variable {F J U V : Type} [Field F] [NumberField F] [Fintype J]

theorem rawVector_embedding_sum (ξ : F) (A : J → F)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
    (h : ∀ (σ : F →ₐ[ℚ] ℂ) j, σ (A j) = X σ j) :
    rawVector ξ A = ∑ σ : F →ₐ[ℚ] ℂ, σ ξ • X σ := by
  classical
  ext j : 1
  have evalSum (s : Finset (F →ₐ[ℚ] ℂ)) :
      (∑ σ ∈ s, σ ξ • X σ) j = ∑ σ ∈ s, σ ξ * X σ j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]
  rw [evalSum]
  change (∑ σ : F →ₐ[ℚ] ℂ, σ ξ * σ (A j)) = _
  exact Finset.sum_congr rfl fun σ _ => congrArg (σ ξ * ·) (h σ j)

variable [Fintype U] [Fintype V] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem rawVector_sample_sum (ξ : F) (t : ℕ)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (coord : U → V → E →L[ℂ] ℂ) (X : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (A (r,c)) = ∏ k : Fin t, coord (r k) (c k) (X σ)) :
    rawVector ξ A = ∑ σ : F →ₐ[ℚ] ℂ, σ ξ • sampleTensorFrob coord t (X σ) :=
  rawVector_embedding_sum ξ A (fun σ => sampleTensorFrob coord t (X σ))
    (fun σ j => site σ j.1 j.2)

theorem rawVector_select_error (t : ℕ)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (coord : U → V → E →L[ℂ] ℂ) (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (A (r,c)) = ∏ k : Fin t, coord (r k) (c k) (X σ))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (coset : Set F) (ε : ℝ)
    (selected : ∃ a ∈ coset,
      ‖(∑ σ : F →ₐ[ℚ] ℂ, σ a • sampleTensorFrob coord t (X σ)) -
        ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤ ε) :
    ∃ a ∈ coset, ‖rawVector a A -
      ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤ ε := by
  obtain ⟨a, ha, he⟩ := selected
  refine ⟨a, ha, ?_⟩
  rw [rawVector_sample_sum a t A coord X site]
  exact he

end Q484.Criterion
