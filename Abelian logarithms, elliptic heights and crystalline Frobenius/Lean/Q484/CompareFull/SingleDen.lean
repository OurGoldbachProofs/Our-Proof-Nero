import Q484.CompareFull.ExpandAlphabet
import Q484.Smooth.IdealNorm

namespace Q484.CompareFull
open Q484.Smooth
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [NumberField K]

private theorem singleDenZero (den : Ideal (𝓞 K)) : IdealClears den (0:K) :=
  fun _ _ => ⟨0, by simp⟩

theorem globalBlocksDen {Λ X : Type} [DecidableEq Λ]
    (Z : UnitSign → Λ → Matrix X X K) (den : Ideal (𝓞 K)) {B : ℝ}
    (hB : 0 ≤ B)
    (hd : ∀ a l i j, IdealClears den (Z a l i j))
    (hs : ∀ a l (τ : K →+* ℂ) i j, ‖τ (Z a l i j)‖ ≤ B) :
    (∀ a i j, IdealClears den (globalBlocks (Z a) i j)) ∧
    (∀ a (τ : K →+* ℂ) i j, ‖τ (globalBlocks (Z a) i j)‖ ≤ B) := by
  constructor
  · intro a i j
    simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    split
    · exact hd _ _ _ _
    · exact singleDenZero den
  · intro a τ i j
    simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    split
    · exact hs _ _ τ _ _
    · simpa using hB

variable {k d m J : ℕ} {β G : Type} [Fintype β] [DecidableEq β]
  [Fintype G] [DecidableEq G] (T Y : Type) [DecidableEq T] [DecidableEq Y]
  (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
  (right : UnitSign → Matrix
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)

theorem singleDen (den : Ideal (𝓞 K)) {B : ℝ} (hB : 0 ≤ B)
    (hleftDen : ∀ r w i j, IdealClears den (left r w i j))
    (hleftSize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ B)
    (hrightDen : ∀ a i j, IdealClears den (right a i j))
    (hrightSize : ∀ a (τ : K →+* ℂ) i j, ‖τ (right a i j)‖ ≤ B) :
    (∀ a i j, IdealClears den (singleLetters T Y left right a i j)) ∧
    (∀ a (τ : K →+* ℂ) i j, ‖τ (singleLetters T Y left right a i j)‖ ≤ B) := by
  constructor
  · rintro (⟨r,w⟩ | a) i j
    · change IdealClears den (fieldOriginalShift T Y r (left r w) i j)
      simp only [fieldOriginalShift, Matrix.of_apply]
      split_ifs
      · exact hleftDen r w _ _
      all_goals exact singleDenZero den
    · exact hrightDen a i j
  · rintro (⟨r,w⟩ | a) τ i j
    · change ‖τ (fieldOriginalShift T Y r (left r w) i j)‖ ≤ B
      simp only [fieldOriginalShift, Matrix.of_apply]
      split_ifs
      · exact hleftSize r w τ _ _
      all_goals simpa using hB
    · exact hrightSize a τ i j

theorem singleDenProduct (D E : Ideal (𝓞 K)) (hD : D ≠ ⊥) (hE : E ≠ ⊥)
    {B C : ℝ} (hB : 0 ≤ B)
    (hleftDen : ∀ r w i j, IdealClears D (left r w i j))
    (hleftSize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ B)
    (hrightDen : ∀ a i j, IdealClears E (right a i j))
    (hrightSize : ∀ a (τ : K →+* ℂ) i j, ‖τ (right a i j)‖ ≤ C) :
    D * E ≠ ⊥ ∧ normalizedLogNorm (D * E) = normalizedLogNorm D + normalizedLogNorm E ∧
    (∀ a i j, IdealClears (D * E) (singleLetters T Y left right a i j)) ∧
    (∀ a (τ : K →+* ℂ) i j, ‖τ (singleLetters T Y left right a i j)‖ ≤ max B C) := by
  refine ⟨mul_ne_zero hD hE, ?_, singleDen T Y left right (D * E)
    (hB.trans (le_max_left B C))
    (fun r w i j => (hleftDen r w i j).restrict Ideal.mul_le_left)
    (fun r w τ i j => (hleftSize r w τ i j).trans (le_max_left _ _))
    (fun a i j => (hrightDen a i j).restrict Ideal.mul_le_right)
    (fun a τ i j => (hrightSize a τ i j).trans (le_max_right _ _))⟩
  have hd : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hD)
  have he : (Ideal.absNorm E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hE)
  unfold normalizedLogNorm
  rw [map_mul, Nat.cast_mul, Real.log_mul hd he, add_div]

end Q484.CompareFull
