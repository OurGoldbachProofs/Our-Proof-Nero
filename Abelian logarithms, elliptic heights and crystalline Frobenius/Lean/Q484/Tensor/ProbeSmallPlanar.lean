import Q484.Tensor.ProbeSmallComparison
import Q484.Tensor.ProbePlanarOfData
import Q484.Tensor.ProjectionPlanar

namespace Q484.Tensor
open Q484.Spectral
noncomputable section

/-- The small index type is sufficient for the node and stopping interfaces. -/
def probeSmallPlanar (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (law : ProbeFlatLaw)
    (flux : fixedTerminalFlux targets) (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    PlanarInput (ProbeIndex δ) := by
  let F := probeFlatCost law seed.choose seed.choose_spec
  letI : Nonempty (ProbeIndex δ) := ⟨⟨probeEncode F,F,rfl⟩⟩
  exact projectionPlanar (fun i : ProbeIndex δ => (probeRepresentative i).plane)
    (fun i => (probeRepresentative i).diagonals)
    (fun i => (probeRepresentative i).support)
    (probeSmallComparison (probePlanarOfData targets data ext law flux seed).comparison)

end
end Q484.Tensor
