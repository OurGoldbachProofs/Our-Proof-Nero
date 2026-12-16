import Q484.Perimeter.Canonical
import Q484.Perimeter.FlatPair
import Q484.Perimeter.FlatPositive
import Q484.Perimeter.Unpriced
import Q484.Perimeter.Theorem
import Q484.Tensor.ProbeSmallPlanar
import Q484.Tensor.ProbeFiniteExtension

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- The binary selector price on an ordinary Euclidean plane is forced by
its two-site metric. No shared-index price law is assumed. -/
theorem ordinary_flat_law : ProbeFlatLaw := by
  intro cost h S _ _ x hx
  let F := canonicalFlat cost h
  have pair := flatPair F h
  have hp := perimeter_from_diagonals (unpricedPlane F (selectorPrice_empty cost))
    (unpricedDiagonals F (selectorPrice_empty cost)) (flatPositive F pair) pair
  exact (F.binary S x hx).trans (hp _ (Set.finite_range x) (Set.range_nonempty x))

/-- Section 2, using the ordinary target family, its CAT(0) extension
(ATG p.22), fixed-terminal flux (ATG Lemma 7.1), and existence of one
ordinary complex plane. The binary price formula is a theorem. -/
def ordinary_planar_input (targets : Set ImageTarget)
    (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    PlanarInput (ProbeIndex δ) :=
  probeSmallPlanar targets data ext ordinary_flat_law flux seed

end
end Q484.Perimeter

#print axioms Q484.Perimeter.ordinary_flat_law
#print axioms Q484.Perimeter.ordinary_planar_input
