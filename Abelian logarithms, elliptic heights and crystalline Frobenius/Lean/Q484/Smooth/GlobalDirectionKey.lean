import Q484.Smooth.GlobalDirectionOption
import Q484.Smooth.GlobalFull
import Q484.Stopping.TargetGridKey
import Q484.Compression.ExpandMatrix

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping Matrix
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] {d : ℕ}
local notation "P" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)

theorem globalDirectionOption_expand (M : α → Matrix (Fin d) (Fin d) ℂ)
    (h : (α → Fin d) → ℂ) (s : ℂ) (p : α → β × Fin d) (j : P ⊕ (α → β)) :
    globalDirectionOption (fun r : α × β => M r.1)
      (s • expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h))
      (fun a => some (p a)) j =
    if j = Sum.inr (fun a => (p a).1) then
      s * globalFullTransform M h (fun a => (p a).2) else 0 := by
  rw [globalDirectionOption_full]
  have hr (y : α → Fin d) :
      expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
        (fullPair (fun a => (p a).1) y).val j =
      if j = Sum.inr (fun a => (p a).1) then h y else 0 := by
    rw [show (fullPair (fun a => (p a).1) y).val =
      splitCornerEquiv (fullSelectionIndices α (β × Fin d))
        (Sum.inr (fullPair (fun a => (p a).1) y)) from rfl, expandMatrix_apply]
    cases j <;> simp [fullDirectionMatrix, fullPair_choice]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hr]
  by_cases hj : j = Sum.inr (fun a => (p a).1)
  · simp only [hj, ↓reduceIte]
    rw [globalFullTransform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  · simp [hj]

theorem globalDirectionOption_key {κ : Type} {k m : ℕ}
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ) (s : ℂ)
    (e : (Fin k → Fin d) ≃ κ)
    (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      (Fin k → β)) × κ)
    (i : Fin m) (j : ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) :
    globalDirectionOption (fun r : Fin k × β => M r.1)
      (s • expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))
      (targetGridEmbedding e coord i) j =
    if j = (coord i).1.val then s * globalFullTransform M h (e.symm (coord i).2) else 0 := by
  rw [collapsedEquiv_val (coord i).1]
  exact globalDirectionOption_expand M h s (targetGridKey e coord i) j

end Q484.Smooth
