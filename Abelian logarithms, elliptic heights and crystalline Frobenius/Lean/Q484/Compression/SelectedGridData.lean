import Q484.Compression.CollapsedEquiv
import Q484.Compression.SelectionBound

noncomputable section
namespace Q484.Compression
set_option synthInstance.maxSize 1536

variable {α β γ τ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem selected_grid_data (r : α × (β × γ) → ℤ)
    (v : (α → γ) → τ → ℤ) (z : (τ → ℤ) →+ ℂ)
    (R : α → ℕ) (V : τ → ℕ)
    (hr : ∀ a b c, (r (a,b,c)).natAbs ≤ R a)
    (hv : ∀ g t, (v g t).natAbs ≤ V t) :
    let F := fullSelectionIndices α (β × γ)
    let U := collapsedFull ↥(Fᶜ) (α → β)
    let E := expandMatrix F (fullDirectionMatrix β (fun g => z (v g)))
    let δ := fun j : ↥U => directionDelta v
      (selectionFrequency r (collapsedEquiv ↥(Fᶜ) (α → β) j))
    (∀ j : ↥U, phaseCoordinates (allSelections α (β × γ)) E
      (fun i => (r i : ℂ)) j.val = z (δ j)) ∧
    ∀ j t, (δ j t).natAbs ≤ Fintype.card (α → γ) * ((∏ a, R a) * V t) := by
  intro F U E δ
  constructor
  · intro j
    rw [collapsedEquiv_val j]
    exact selected_grid_coordinate r v z _
  · intro j t
    exact selection_delta_bound r _ v R V hr hv t

end Q484.Compression
