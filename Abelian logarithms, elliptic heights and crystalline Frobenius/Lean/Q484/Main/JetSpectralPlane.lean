import Q484.Perimeter.FlatLaw
import Q484.Tensor.ProbePlaneSeed

namespace Q484.Main
open Q484.Spectral Q484.Tensor Q484.Perimeter
noncomputable section

/-- The fixed-terminal comparison uses the complete family of ordinary
targets. An isometric plane supplies a seed after restricting its cost.
No perimeter formula is part of the input. -/
def jet_spectral_plane (targets : Set ImageTarget)
    (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun)
    (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    PlanarInput (ProbeIndex δ) := by
  let seed := probePlaneSeed T hT embedding iso
  let F := probeFlatCost ordinary_flat_law seed.choose seed.choose_spec
  letI : Nonempty (FlatCost (finiteHullExtension δ)) := ⟨F⟩
  letI : Nonempty (ProbeIndex δ) := ⟨⟨probeEncode F,F,rfl⟩⟩
  exact projectionPlanar (fun i : ProbeIndex δ => (probeRepresentative i).plane)
    (fun i => (probeRepresentative i).diagonals)
    (fun i => (probeRepresentative i).support)
    (probeSmallComparison (probePlanarInput targets ord ext ordinary_flat_law flux inferInstance).comparison)

end
end Q484.Main
#print axioms Q484.Main.jet_spectral_plane
