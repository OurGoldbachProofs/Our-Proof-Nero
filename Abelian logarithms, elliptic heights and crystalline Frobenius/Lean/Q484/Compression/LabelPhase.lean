import Q484.Smooth.LabelAction
import Q484.Compression.PhaseLinear

namespace Q484.Compression
open Q484.Smooth

variable {σ Λ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq Λ] [DecidableEq ι]

theorem labelAction_phase (full : Finset σ) (m J : ℕ)
    (u : (↥full → Λ) → ℂ × (σ → ℂ)) (S : Finset (Finset ι))
    (E : Matrix ↥S σ ℂ) (r : ι → ℂ)
    (h : ∀ l, (u l).2 = phaseCoordinates S E r) :
    labelAction full m J u = Matrix.blockDiagonal (fun l => Complex.exp (u l).1 •
      retainedMatrix full m J (polyMul (phaseCoupling (J + full.card * (m-1))
        expWeight (phase S (rowForm E) r)))) := by
  simp only [labelAction, phaseAction, h, phaseLinear, phase_linear]

end Q484.Compression
