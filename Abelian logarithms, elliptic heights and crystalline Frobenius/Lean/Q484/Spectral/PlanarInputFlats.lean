import Q484.Spectral.FlatPlaneLaws
import Q484.Spectral.PlanarInputTargets

namespace Q484.Spectral
open Q484.Tensor

/-- Plane systems are chosen from simultaneous costs on the Euclidean flat.
The only diagonal datum in a FlatCost is the binary diagonal on the full list
of points (ATG 4.2). -/
noncomputable def planarInputOfFlats {Γ : Type*} [Nonempty Γ]
    (targets : Set ImageTarget)
    (F : Γ → FlatCost (finiteHullExtension δ))
    (ord : ∀ T ∈ targets, T.ordinary) (ext : ∀ T ∈ targets, T.kirszbraun)
    (lim : isometricTargetLimit targets (fun γ => (F γ).plane))
    (flux : fixedTerminalFlux targets) : PlanarInput Γ :=
  planarInputOfTargets targets (fun γ => (F γ).plane) (fun γ => (F γ).diagonals)
    (fun γ => (F γ).support) ord ext lim flux

end Q484.Spectral
