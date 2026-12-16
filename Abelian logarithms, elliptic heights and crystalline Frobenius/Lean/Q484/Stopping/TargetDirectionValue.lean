import Q484.Stopping.TargetSample
import Q484.Smooth.GlobalBothCoefficient

namespace Q484.Stopping
open Q484.Readout Q484.Main Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000 in
theorem target_direction_value {β : Type} [Fintype β] [DecidableEq β]
    {n d k m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      (Fin k → β)) × (Fin k → Letter (Fin n))) :
    globalDirectionValue (fun _ : Fin k => shiftBasisMatrix h period t mark)
      (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)) (targetWord k h) coord =
    fun r p => if (coord p).1 = r then
      sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
        (t mark) (coord p).2 else 0 := by
  funext r p
  simp only [globalDirectionValue, target_sample, Equiv.apply_symm_apply]

end Q484.Stopping
