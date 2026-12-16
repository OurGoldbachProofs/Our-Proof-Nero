import Q484.Compression.SelectedCoordinate
import Q484.Smooth.PhaseAction

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem expanded_proper {ι U : Type*} [DecidableEq ι] [DecidableEq U] [Fintype U]
    (S : Finset (Finset ι)) (full : Finset ↥S) (H : Matrix ↥full U ℂ)
    (r : ι → ℂ) (q : ↥(fullᶜ)) :
    phaseCoordinates S (expandMatrix full H) r (Sum.inl q) =
      ∏ i ∈ q.val.val, r i := by
  unfold phaseCoordinates
  rw [← (splitCornerEquiv full).sum_comp, Fintype.sum_sum_type]
  simp only [expandMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp [Matrix.one_apply, mul_ite]
  <;> rfl

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]

def physicalVector (r : α × (β × γ) → ℂ) (h : (α → γ) → ℂ) :
    (↥((fullSelectionIndices α (β × γ))ᶜ) ⊕ (α → β)) → ℂ
  | .inl q => ∏ i ∈ q.val.val, r i
  | .inr f => ∑ g : α → γ, (∏ a, r (a, f a, g a)) * h g

theorem physical_coordinates (r : α × (β × γ) → ℂ) (h : (α → γ) → ℂ) :
    phaseCoordinates (allSelections α (β × γ))
      (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)) r =
      physicalVector r h := by
  funext x
  cases x with
  | inl q => exact expanded_proper _ _ _ _ q
  | inr f =>
    rw [expanded_coordinate, physicalVector]
    calc
      _ = ∑ p : (α → β) × (α → γ),
          (∏ a, r (a, p.1 a, p.2 a)) * (if f = p.1 then h p.2 else 0) := by
        apply Fintype.sum_equiv (fullPairEquiv α β γ)
        intro q
        rw [fullPairEquiv_apply, fullPairEquiv_prod]
        simp only [fullDirectionMatrix, Matrix.of_apply]
        by_cases he : f = (fun a => (fullDirectionChoice q a).1)
        · simp only [ite_eq_left he]
        · simp only [ite_eq_right he]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [mul_ite]

theorem physical_phase_linear (r : α × (β × γ) → ℂ) (h : (α → γ) → ℂ) :
    phase (allSelections α (β × γ))
      (rowForm (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h))) r =
      phaseLinear (physicalVector r h) := by
  rw [phase_linear, physical_coordinates] <;> rfl

end Q484.Corners

