import Q484.Compression.DirectionForm
import Q484.Compression.DirectionPair
import Q484.Compression.ExpandedCoordinate

noncomputable section
namespace Q484.Compression
set_option synthInstance.maxSize 1536

variable {α β γ τ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def selectionFrequency (r : α × (β × γ) → ℤ) (f : α → β) (g : α → γ) : ℤ :=
  ∏ a, r (a,f a,g a)

theorem selected_coordinate (r : α × (β × γ) → ℤ)
    (h : (α → γ) → ℂ) (f : α → β) :
    phaseCoordinates (allSelections α (β × γ))
      (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h))
      (fun i => (r i : ℂ)) (Sum.inr f) =
      ∑ g, (selectionFrequency r f g : ℂ) * h g := by
  classical
  rw [expanded_coordinate]
  calc
    _ = ∑ p : (α → β) × (α → γ),
        (selectionFrequency r p.1 p.2 : ℂ) * (if f = p.1 then h p.2 else 0) := by
      apply Fintype.sum_equiv (fullPairEquiv α β γ)
      intro q
      rw [fullPairEquiv_apply,fullPairEquiv_prod]
      simp only [selectionFrequency,Int.cast_prod,fullDirectionMatrix,Matrix.of_apply]
      by_cases he : f = (fun a => (fullDirectionChoice q a).1)
      · simp only [ite_eq_left he]
      · simp only [ite_eq_right he]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [mul_ite]

theorem selected_grid_coordinate (r : α × (β × γ) → ℤ)
    (v : (α → γ) → τ → ℤ) (z : (τ → ℤ) →+ ℂ) (f : α → β) :
    phaseCoordinates (allSelections α (β × γ))
      (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β (fun g => z (v g))))
      (fun i => (r i : ℂ)) (Sum.inr f) =
      z (directionDelta v (selectionFrequency r f)) := by
  rw [selected_coordinate]
  exact directionForm v z (selectionFrequency r f)

end Q484.Compression

