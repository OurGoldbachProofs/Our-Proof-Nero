import Q484.Compression.CollapsedRank
import Q484.Compression.SelectionCorner
import Q484.Compression.FullDirection

noncomputable section
namespace Q484.Compression
set_option synthInstance.maxSize 2048
open MvPolynomial


variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]

def directionalCorner (ρ : α × (β × γ) → ℂ) (h : (α → γ) → ℂ) :=
  collapsedSub (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    (cornerDownMatrix (allSelections α (β × γ)) ρ)

theorem directional_conjugation (ρ : α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J : ℕ)
    (p : MvPolynomial (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) ℂ)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let C := retainedMatrix F m J (subEnd (directionalCorner ρ h))
    let D := retainedMatrix F m J (subEnd (directionalCorner (-ρ) h))
    let M := retainedMatrix F m J (polyMul p)
    let T := retainedMatrix F m J (polyMul (aeval (linearFormSub (directionalCorner ρ h)) p))
    C * D = 1 ∧ D * C = 1 ∧ J * (T - C * M * D).rank ≤
      (Fᶜ).card * (Fintype.card (α → β) * (m-1)) * Fintype.card (RetainedBox F m J) :=
  collapsed_conjugation (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    _ _ (selectionCorner_fixed_row ρ) (selectionCorner_fixed_row (-ρ))
    (selectionCorner_neg_mul ρ) (selectionCorner_mul_neg ρ) m J p hd

end Q484.Compression




