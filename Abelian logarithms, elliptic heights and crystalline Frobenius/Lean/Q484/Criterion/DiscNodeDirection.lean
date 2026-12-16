import Q484.Criterion.JetCoefficients
import Q484.General.MovingDirection
import Q484.Readout.NodeGridTarget

namespace Q484.Criterion
open MvPolynomial Q484.Readout Q484.Main Q484.Stopping Q484.General Q484.Compression
open scoped Classical

variable {F : Type} [Field F] [CharZero F] {n d : ℕ}

theorem discNodeJet (τ : F →+* ℂ)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (k : ℕ)
    (a : Fin n → ℤ) (f : MvPolynomial (Fin n) ℚ)
    (z : Fin n → F) (y : Fin n → ℂ) (hy : τ ∘ z = y) :
    (fun i => τ (eval z ((jetCoefficients F k a f ∘ targetWord k h) i))) =
      nodeDirection h k f a y := by
  have he : τ.toRatAlgHom.comp (aeval z) = aeval y := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun hy i
  unfold nodeDirection
  rw [← jetTensor_evaluate]
  funext i
  simp only [Function.comp_apply, jetCoefficients, ← eval₂_eq_eval_map, ← aeval_def]
  exact DFunLike.congr_fun he _

set_option maxHeartbeats 1200000 in
theorem discNodeDirection (β : Type) [Fintype β] [DecidableEq β] (τ : F →+* ℂ)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (k : ℕ)
    (a : Fin n → ℤ) (f : MvPolynomial (Fin n) ℚ)
    (z : Fin n → F) (y : Fin n → ℂ) (hy : τ ∘ z = y) :
    ∀ c j, τ (((movingDirection β (jetCoefficients F k a f ∘ targetWord k h)).map
      (eval z)) c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
        (fullDirectionMatrix β (nodeDirection h k f a y)) c j := by
  have hm := movingDirection_eval β (jetCoefficients F k a f ∘ targetWord k h) z τ
  rw [discNodeJet τ h k a f z y hy] at hm
  intro c j
  exact congrArg (fun M : Matrix _ _ ℂ => M c j) hm

end Q484.Criterion
