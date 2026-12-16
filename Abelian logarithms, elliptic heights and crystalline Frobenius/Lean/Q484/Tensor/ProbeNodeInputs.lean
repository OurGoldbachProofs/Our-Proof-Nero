import Q484.Tensor.ProbeSmallPlanar
import Q484.Tensor.ProductOfFull

namespace Q484.Tensor
open Q484.Spectral
noncomputable section

/-- The four system arguments of box_projected_node_tolerance, at universe zero. -/
theorem probeNodeInputs (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (law : ProbeFlatLaw)
    (flux : fixedTerminalFlux targets) (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    Nonempty (ProbeIndex δ) ∧
    ∃ system : ProbeIndex δ → WholePlane (finiteHullExtension δ),
      (∀ γ, (system γ).diagonals) ∧ (∀ γ, (system γ).supportLaw) ∧
      productComparison system := by
  let P := probeSmallPlanar targets data ext law flux seed
  exact ⟨P.inhabitedSystems, P.system, P.shared, P.support, productOfFull P.comparison⟩

end
end Q484.Tensor
