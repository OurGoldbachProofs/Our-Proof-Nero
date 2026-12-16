import Q484.Tensor.ProbeLimitOrdinary
import Q484.Spectral.PlanarInputFlats

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

theorem probeTargetsLimit (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (law : ProbeFlatLaw) :
    isometricTargetLimit targets (fun F : FlatCost (finiteHullExtension δ) => F.plane) := by
  intro T a p hT ha short _ U _ hd
  have ho := fun i => ord _ (hT i)
  let F := probeFlatCost law (probePriceLimit T a p U)
    (probeLimitOrdinary T a p U ha short ho hd)
  refine ⟨F,?_⟩
  intro S _ x hx ap D _ V hv
  rw [← (F.atNormal x hx ap).value D V hv]
  exact probePriceLimit_tendsto T a p U ha short ho S x D V

def probePlanarInput (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (law : ProbeFlatLaw)
    (flux : fixedTerminalFlux targets) (seed : Nonempty (FlatCost (finiteHullExtension δ))) :
    PlanarInput (FlatCost (finiteHullExtension δ)) :=
  letI := seed
  planarInputOfFlats targets id ord ext (probeTargetsLimit targets ord law) flux

end
end Q484.Tensor

