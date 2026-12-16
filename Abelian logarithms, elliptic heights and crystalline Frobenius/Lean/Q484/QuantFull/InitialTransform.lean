import Q484.QuantFull.GridCorrected

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Smooth
open scoped Matrix

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] {d : ℕ}

theorem initialTransform (k : ℕ) (e : Fin d ≃ Letter ι) (σ₀ : K →ₐ[ℚ] ℂ)
    (τ : ℂ) (U₀ : Matrix ι ι ℂ) (v : ι → ℂ) :
    globalFullTransform (fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix v).submatrix e e)ᵀ)
      (fun j => σ₀ (pureCoordinates k (jetDirection ι K) (wordEquiv k e j))) =
        sample k τ U₀ v ∘ wordEquiv k e := by
  have hd (i : Letter ι) : σ₀ (jetDirection ι K i) = jetDirection ι ℂ i := by
    rcases i with (_ | i | ij)
    · exact map_one σ₀
    · exact map_zero σ₀
    · change σ₀ ((1 : Matrix ι ι K) ij.1 ij.2) = (1 : Matrix ι ι ℂ) ij.1 ij.2
      simp [Matrix.one_apply, apply_ite]
  have hp : (fun j => σ₀ (pureCoordinates k (jetDirection ι K) (wordEquiv k e j))) =
      pureCoordinates k (jetDirection ι ℂ) ∘ wordEquiv k e := by
    funext j
    simp only [Function.comp_apply, pureCoordinates, map_prod, hd]
  rw [hp]
  change tensorAction k ((periodDiagonal τ U₀ * jetMatrix v).submatrix e e)
    (pureCoordinates k (jetDirection ι ℂ) ∘ wordEquiv k e) = _
  rw [tensorPermute, tensorAction_mul_pure, jetDirection_image]
  rfl

#print axioms initialTransform
end Q484.QuantTheta

