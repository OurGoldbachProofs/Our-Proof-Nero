import Q484.Criterion.DiscJetTrue
import Q484.Criterion.DiscPure
import Q484.General.MovingDirection
import Q484.Stopping.TargetSample

namespace Q484.Criterion
open Q484.Readout Q484.Main Q484.General Q484.Compression Q484.Smooth Q484.Stopping MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000

variable {F K L : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Field L] [CharZero L] {n d k : ℕ} (β : Type) [Fintype β] [DecidableEq β]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem discDirection (τ : F →+* ℂ) (σ : F →+* K) (φ : K →+* L)
    (x : Fin n → K) (v : Fin n → L) (hx : φ ∘ x = v) (a : Fin n → ℤ)
    (f : MvPolynomial (Fin n) ℚ) (hf : aeval v f = 0)
    (w : ↥(allSelections (Fin k) (β × Fin d)) →
      ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β) → F)
    (hw : ∀ i j, τ (w i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h))) i j) :
    ∀ i j, eval₂ σ x (movingDirection β (jetCoefficients F k a f ∘ targetWord k h) i j) =
      σ (w i j) := by
  have hp : ∀ i j, w i j =
      movingDirection β (pureCoordinates k (jetDirection (Fin n) F ∘ targetLetter h)) i j := by
    intro i j
    apply τ.injective
    rw [hw]
    have hm := movingDirection_map β (pureCoordinates k (jetDirection (Fin n) F ∘ targetLetter h)) τ
    rw [discPure_map, movingDirection_complex] at hm
    exact (congrFun (congrFun hm i) j).symm
  have ht : (fun g => eval₂Hom σ x ((jetCoefficients F k a f ∘ targetWord k h) g)) =
      pureCoordinates k (jetDirection (Fin n) K ∘ targetLetter h) := by
    funext g
    rw [discPure_comp]
    change eval₂ σ x (jetCoefficients F k a f (targetWord k h g)) = _
    rw [eval₂_eq_eval_map, discJetTrue σ φ x v hx k a f hf]
    rfl
  have hm := movingDirection_map β (jetCoefficients F k a f ∘ targetWord k h) (eval₂Hom σ x)
  have hn := movingDirection_map β (pureCoordinates k (jetDirection (Fin n) F ∘ targetLetter h)) σ
  rw [ht] at hm
  rw [discPure_map] at hn
  intro i j
  rw [hp]
  exact congrFun (congrFun (hm.trans hn.symm) i) j

end Q484.Criterion
