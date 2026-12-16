import Q484.Compression.DirectionalRank
import Q484.Compression.LocalRank

noncomputable section
namespace Q484.Corners
open Q484.Compression MvPolynomial
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype I] [DecidableEq I]

/-- The last proper layers, summed over all registers. The corner can depend
on the box and the multiplication polynomial on the individual register. -/
theorem taylor_registers (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card)
    (budget : R ^ 18 * (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ)
      (α → β))ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let X := RetainedBox F m J
    let C := fun i => retainedMatrix F m J (subEnd (directionalCorner (ρ i) h))
    let D := fun i => retainedMatrix F m J (subEnd (directionalCorner (-ρ i) h))
    let M := fun p : I → MvPolynomial (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) ℂ =>
      Matrix.blockDiagonal (fun i => retainedMatrix F m J (polyMul (p i)))
    Matrix.blockDiagonal C * Matrix.blockDiagonal D = 1 ∧
    Matrix.blockDiagonal D * Matrix.blockDiagonal C = 1 ∧
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j) →
      Matrix.blockDiagonal D * registerShift X Z * Matrix.blockDiagonal C = registerShift X Z) ∧
    ∀ p : I → MvPolynomial (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) ℂ, R ^ 18 * (M (fun i => aeval (linearFormSub (directionalCorner (ρ i) h)) (p i)) -
      Matrix.blockDiagonal C * M p * Matrix.blockDiagonal D).rank ≤ Fintype.card (X × I) := by
  intro F X C D M
  have inv (i : I) := directional_conjugation (ρ i) h m J 0 hd
  have cd (i : I) : C i * D i = 1 := (inv i).1
  have dc (i : I) : D i * C i = 1 := (inv i).2.1
  refine ⟨local_inverse C D cd, local_inverse D C dc, ?_, ?_⟩
  · intro Z hz
    apply local_conjugation D C Z _ dc
    intro i j hij
    exact congrArg (fun r => retainedMatrix F m J (subEnd (directionalCorner (-r) h)))
      (hz i j hij)
  · intro p
    let d := (Fᶜ).card * (Fintype.card (α → β) * (m-1))
    have bound : R ^ 18 * d ≤ J := by
      unfold d
      rw [Fintype.card_fun]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.sub_le m 1)))) budget
    have scale (r : ℕ) (hr : J * r ≤ d * Fintype.card (X × I)) :
        R ^ 18 * r ≤ Fintype.card (X × I) := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [mul_left_comm J]
      exact (Nat.mul_le_mul_left _ hr).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ bound)
    apply scale
    exact local_rank C D _ _ J d (fun i =>
      (directional_conjugation (ρ i) h m J (p i) hd).2.2)

end Q484.Corners

