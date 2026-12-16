import Q484.General.AssignedLetter

namespace Q484.General
open Q484.Compression Q484.Tensor Q484.Spectral
variable {X Core A Rep J T F : Type} [Fintype Core] [DecidableEq Core]
  [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]

theorem assigned_bounds (i : Matrix ((Core × A) × Rep) X ℂ)
    (p : Matrix X ((Core × A) × Rep) ℂ) {u v : ℝ}
    (hi : ∀ x y, ‖i x y‖ ≤ v) (hp : ∀ x y, ‖p x y‖ ≤ u) :
    let P := inclusion (assignedEquiv Core A Rep).toEmbedding
    (∀ x y, ‖(p * P.transpose) x y‖ ≤ u) ∧ (∀ x y, ‖(P * i) x y‖ ≤ v) := by
  let e := assignedEquiv Core A Rep
  intro P
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := e.surjective y
    simpa [P, Matrix.mul_apply, inclusion, Function.swap, e] using hp x z
  · intro x y
    obtain ⟨z,rfl⟩ := e.surjective x
    simpa [P, Matrix.mul_apply, inclusion, e] using hi z y

theorem assigned_weighted_bound [Field F] (τ : F →+* ℂ) (w : T → J → F)
    (block : T → J → A → Matrix Core Core ℂ) (S : Finset J) (c : T → J → ℝ)
    (h : ∀ t j, j ∈ S → ∀ b x y, ‖block t j b x y‖ ≤ c t j)
    (t : T) (b : Fin (Fintype.card A)) (x y : Core) :
    ‖(∑ j ∈ S, τ (w t j) • block t j ((Fintype.equivFin A).symm b)) x y‖ ≤
      ∑ j ∈ S, ‖τ (w t j)‖ * c t j := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (h t j hj _ x y) (norm_nonneg _)

end Q484.General
