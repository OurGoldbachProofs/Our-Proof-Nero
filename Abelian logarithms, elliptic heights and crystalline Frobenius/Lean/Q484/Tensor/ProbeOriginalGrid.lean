import Q484.Tensor.ProbeMeshSample
import Q484.Tensor.ProbeOriginalGridOfMesh
import Q484.Tensor.ProbeOriginalPlanar
import Q484.Tensor.ProbeEnvelopeGrid

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem probeOriginalGrid {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) (h : ProbeImageAxioms ok G)
    (shared : ∀ γ, (G γ).diagonals)
    (metric : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ)
      (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) (γ : Γ),
      wireMetric ((G γ).atSites S p hp ap) p (Δ (Set.range p)))
    (net : ProbeNetworkLaw ok)
    (agree : ∀ s : Set (ℝ × ℝ), s.Finite → s.Nonempty → Δ s = δ s) :
    productGridSamples G := by
  letI : ProbeMeshInput := ⟨@probeMeshSample⟩
  exact probeOriginalGridOfMesh ok G h shared metric net agree

end
end Q484.Tensor
