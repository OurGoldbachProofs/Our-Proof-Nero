import Q484.Upper.EncodedIdeal

namespace Q484.Upper
open Q484.Smooth
open scoped NumberField

variable {K X T : Type} [Field K] [NumberField K] {k m : ℕ}

theorem selectedIdeal (Z₁ : T → (Fin k → ℤ) → Matrix X X K)
    (Z₂ : T → Finset (Fin k) → Matrix X X K)
    (J₁ J₂ : Ideal (𝓞 K)) (h₁ : J₁ ≠ ⊥) (h₂ : J₂ ≠ ⊥)
    {B₁ B₂ W : ℝ}
    (hz₁ : ∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) → ∀ x y, IdealClears J₁ (Z₁ t v x y))
    (hz₂ : ∀ t l x y, IdealClears J₂ (Z₂ t l x y))
    (hs₁ : ∀ t (v : Fin k → ℤ), (∀ j, (v j).natAbs ≤ m) →
      ∀ (σ : K →+* ℂ) x y, ‖σ (Z₁ t v x y)‖ ≤ B₁)
    (hs₂ : ∀ t l (σ : K →+* ℂ) x y, ‖σ (Z₂ t l x y)‖ ≤ B₂)
    (hn : ((k * (3 * 2^k) : ℕ) : ℝ) * (normalizedLogNorm J₁ + normalizedLogNorm J₂)
      ≤ W * Real.log 2) :
    let encode := fun (t : T) (l : (Fin k → ℤ) ⊕ Finset (Fin k)) => (t,l)
    let Z := fun tl : T × ((Fin k → ℤ) ⊕ Finset (Fin k)) => Sum.elim (Z₁ tl.1) (Z₂ tl.1) tl.2
    J₁ * J₂ ≠ ⊥ ∧
    (∀ t l, boundedLetter m l → ∀ x y, IdealClears (J₁ * J₂) (Z (encode t l) x y)) ∧
    (∀ t l, boundedLetter m l → ∀ (σ : K →+* ℂ) x y,
      ‖σ (Z (encode t l) x y)‖ ≤ max B₁ B₂) ∧
    ((k * (3 * 2^k) : ℕ) : ℝ) * normalizedLogNorm (J₁ * J₂) ≤ W * Real.log 2 := by
  intro encode Z
  refine ⟨mul_ne_zero h₁ h₂, ?_, ?_, ?_⟩
  · intro t l hl x y
    cases l with
    | inl v => exact (hz₁ t v hl x y).restrict Ideal.mul_le_left
    | inr s => exact (hz₂ t s x y).restrict Ideal.mul_le_right
  · intro t l hl σ x y
    cases l with
    | inl v => exact (hs₁ t v hl σ x y).trans (le_max_left _ _)
    | inr s => exact (hs₂ t s σ x y).trans (le_max_right _ _)
  · rw [encodedIdealNorm J₁ J₂ h₁ h₂]
    exact hn

end Q484.Upper

