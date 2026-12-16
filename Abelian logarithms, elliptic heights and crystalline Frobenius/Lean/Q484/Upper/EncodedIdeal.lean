import Q484.Smooth.WordLocal
import Q484.Smooth.GridDenNorm

namespace Q484.Upper
open Q484.Smooth
open scoped NumberField

variable {K X T : Type} [Field K] [NumberField K] {k m : ℕ}

theorem encodedIdealNorm (J₁ J₂ : Ideal (𝓞 K)) (h₁ : J₁ ≠ ⊥) (h₂ : J₂ ≠ ⊥) :
    normalizedLogNorm (J₁ * J₂) = normalizedLogNorm J₁ + normalizedLogNorm J₂ := by
  have hD : (Ideal.absNorm J₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h₁)
  have hE : (Ideal.absNorm J₂ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h₂)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul hD hE]
  ring

theorem encodedIdeal (Z₁ : (Fin k → ℤ) → Matrix X X K)
    (Z₂ : T → Finset (Fin k) → Matrix X X K)
    (J₁ J₂ : Ideal (𝓞 K)) (h₁ : J₁ ≠ ⊥) (h₂ : J₂ ≠ ⊥)
    {B₁ B₂ W : ℝ}
    (hz₁ : ∀ v : Fin k → ℤ, (∀ j, (v j).natAbs ≤ m) → ∀ x y, IdealClears J₁ (Z₁ v x y))
    (hz₂ : ∀ t l x y, IdealClears J₂ (Z₂ t l x y))
    (hs₁ : ∀ v : Fin k → ℤ, (∀ j, (v j).natAbs ≤ m) →
      ∀ (σ : K →+* ℂ) x y, ‖σ (Z₁ v x y)‖ ≤ B₁)
    (hs₂ : ∀ t l (σ : K →+* ℂ) x y, ‖σ (Z₂ t l x y)‖ ≤ B₂)
    (hn : ((k * (3 * 2^k) : ℕ) : ℝ) * (normalizedLogNorm J₁ + normalizedLogNorm J₂)
      ≤ W * Real.log 2) :
    let encode := fun t : T => Sum.map (id : (Fin k → ℤ) → _) (fun l : Finset (Fin k) => (t,l))
    let Z := Sum.elim Z₁ (fun tl : T × Finset (Fin k) => Z₂ tl.1 tl.2)
    J₁ * J₂ ≠ ⊥ ∧
    (∀ t l, boundedLetter m l → ∀ x y, IdealClears (J₁ * J₂) (Z (encode t l) x y)) ∧
    (∀ t l, boundedLetter m l → ∀ (σ : K →+* ℂ) x y,
      ‖σ (Z (encode t l) x y)‖ ≤ max B₁ B₂) ∧
    ((k * (3 * 2^k) : ℕ) : ℝ) * normalizedLogNorm (J₁ * J₂) ≤ W * Real.log 2 := by
  intro encode Z
  refine ⟨mul_ne_zero h₁ h₂, ?_, ?_, ?_⟩
  · intro t l hl x y
    cases l with
    | inl v => exact (hz₁ v hl x y).restrict Ideal.mul_le_left
    | inr s => exact (hz₂ t s x y).restrict Ideal.mul_le_right
  · intro t l hl σ x y
    cases l with
    | inl v => exact (hs₁ v hl σ x y).trans (le_max_left _ _)
    | inr s => exact (hs₂ t s σ x y).trans (le_max_right _ _)
  · rw [encodedIdealNorm J₁ J₂ h₁ h₂]
    exact hn

end Q484.Upper
