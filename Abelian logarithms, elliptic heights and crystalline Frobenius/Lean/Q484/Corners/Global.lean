import Q484.Corners.Taylor
import Q484.Compression.PhaseRank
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
theorem global_phase (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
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
    ∀ (Δ : I → α × (β × γ) → ℂ) (n : ℕ) (w : I → ℕ → ℂ),
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let P := fun (r : I → α × (β × γ) → ℂ) i => phaseCoupling n (w i)
      (phase (allSelections α (β × γ)) (rowForm E) (r i))
    R ^ 18 * (M (P (ρ + Δ)) - Matrix.blockDiagonal C * M (P Δ) *
      Matrix.blockDiagonal D).rank ≤ Fintype.card (X × I) := by
  intro F X C D M
  obtain ⟨cd,dc,shift,err⟩ := taylor_registers ρ h m J R hJ hd budget
  refine ⟨cd,dc,shift,?_⟩
  intro Δ n w E P
  have eq : (fun i => aeval (linearFormSub (directionalCorner (ρ i) h)) (P Δ i)) =
      P (ρ + Δ) := by
    funext i
    exact phaseCoupling_substitution (allSelections α (β × γ)) E
      (directionalCorner (ρ i) h) (ρ i) (Δ i) (allSelections_down α (β × γ))
      (expandMatrix_intertwine _ _ _ (selectionCorner_fixed_row (ρ i))) n (w i)
  have he := err (P Δ)
  rw [eq] at he
  exact he

end Q484.Corners
