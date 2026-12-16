import Q484.Spectral.TargetNetwork
import Q484.Spectral.TargetKirszbraun
import Q484.Spectral.PlanarImageInput

namespace Q484.Spectral
open Q484.Tensor

noncomputable def planarInputOfTargets {Γ : Type*} [Nonempty Γ]
    (targets : Set ImageTarget)
    (system : Γ → WholePlane (finiteHullExtension δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (ord : ∀ T ∈ targets, T.ordinary) (ext : ∀ T ∈ targets, T.kirszbraun)
    (lim : isometricTargetLimit targets system) (flux : fixedTerminalFlux targets) :
    PlanarInput Γ :=
  planarImageInput system shared support (targetImages targets)
    (targetAxioms targets system ord (targetLimit_normalized targets system lim))
    (targetGeometry targets ord)
    (chamberLegFlux_of_terminal targets ord (fun T hT => (ext T hT).extension) flux)

end Q484.Spectral
