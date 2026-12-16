import Q484.Perimeter.FlatLaw
import Q484.Tensor.ProbePlaneSeed
import Q484.Tensor.ProductOfFull

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
noncomputable section

/-- Start with finite extension (ATG p.22) on the family used by ATG
Lemma 7.1, and an embedded ordinary complex plane (ATG p.74, proof of
Theorem 1.1, first paragraph). No price formula for this plane is used. -/
def planar_from_embedding (targets : Set ImageTarget)
    (data : ∀ T ∈ targets, ProbeTargetData T)
    (sep : ∀ T ∈ targets, ∀ a b, T.dist a b ≤ 0 → a = b)
    (extend : ∀ T ∈ targets, ∀ s : Set (ℝ × ℝ), s.Finite → ∀ y : ↥s → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength i.val j.val) →
      ∃ p : ℝ × ℝ → T.Y, (∀ i : ↥s, p i.val = y i) ∧
        ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v)
    (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (raw : ProbeTargetData T) (p : ℝ × ℝ → T.Y)
    (hp : ∀ x y, T.dist (p x) (p y) = cartesianLength x y) :
    PlanarInput (ProbeIndex δ) :=
  ordinary_planar_input targets data
    (fun U h => probeFiniteExtension U (sep U h) (extend U h)) flux
    (probePlaneSeed T raw.ordinary p hp)

end
end Q484.Perimeter

#print axioms Q484.Perimeter.planar_from_embedding
