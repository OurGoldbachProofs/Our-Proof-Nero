import Q484.Spectral.FixedTerminalFlux
import Q484.Spectral.TargetLimit

namespace Q484.Spectral
open Q484.Tensor

theorem networkLawOfTargets {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (targets : Set ImageTarget) (system : Γ → WholePlane Δ)
    (ord : ∀ T ∈ targets, T.ordinary) (ext : ∀ T ∈ targets, T.extension)
    (lim : isometricTargetLimit targets system) (flux : fixedTerminalFlux targets) :
    ProbeNetworkLaw (targetImages targets) :=
  networkLawOfImages _ system
    (targetAxioms targets system ord (targetLimit_normalized targets system lim))
    (targetGeometry targets ord)
    (terminalFluxOfLegs _ (chamberLegFlux_of_terminal targets ord ext flux))

end Q484.Spectral
