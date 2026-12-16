import Q484.Compression.GridMainNorm
import Q484.Compression.CosetReindex

namespace Q484.Compression
open scoped Classical

variable {Ξ η J D W T ι : Type} [Fintype η] [Fintype T]
  [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype D] [Fintype W]
  [DecidableEq J] [DecidableEq D] [DecidableEq W]

theorem mode_coset_entry (n : ι → ℕ) [∀ i, NeZero (n i)]
    (indices : Ξ → Finset η) (weights : Ξ → η → T → ℂ)
    (shifts : Ξ → η → T → ι → ℤ)
    (passive : Ξ → η → Matrix (J × (D × W)) (J × (D × W)) ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ l p, p ∈ indices l → ∀ j, ‖weights l p j‖ ≤ 1)
    (hp : ∀ l p, p ∈ indices l → ∀ x y, ‖passive l p x y‖ ≤ B) :
    let F := AddChar (faceBox n) ℂ
    let wave := fun l p j (φ : F) =>
      weights l p j * φ (-(signedFaceShift n (shifts l p j)))
    let M := fun l (φ : T → F) =>
      ∑ p ∈ indices l, (∏ j, wave l p j (φ j)) • passive l p
    ∀ l ad x y, ‖cosetLetter M l ad x y‖ ≤ (Fintype.card η : ℝ) * B := by
  intro F wave M l ad x y
  refine (mode_letter_norm (indices l) (fun p => ∏ j, wave l p j (ad.1 j))
    (passive l) (fun _ => B) ?_ (hp l) (x.1,ad.2,x.2) (y.1,ad.2,y.2)).trans ?_
  · intro p h
    rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (g := fun _ : T => (1 : ℝ))
      (fun _ _ => norm_nonneg _) ?_) (by simp)
    intro j _
    unfold wave
    rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hw l p h j
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hB

end Q484.Compression
