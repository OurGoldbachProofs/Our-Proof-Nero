import Q484.Tensor.ProbeTargetsLimit
import Q484.Tensor.ProbeTargetData

namespace Q484.Tensor
open Q484.Spectral
noncomputable section

def probePlanarOfData (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (law : ProbeFlatLaw)
    (flux : fixedTerminalFlux targets) (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    PlanarInput (FlatCost (finiteHullExtension δ)) := by
  letI : Nonempty (FlatCost (finiteHullExtension δ)) :=
    ⟨probeFlatCost law seed.choose seed.choose_spec⟩
  exact probePlanarInput targets (fun T ht => (data T ht).ordinary) ext law flux inferInstance

end
end Q484.Tensor

