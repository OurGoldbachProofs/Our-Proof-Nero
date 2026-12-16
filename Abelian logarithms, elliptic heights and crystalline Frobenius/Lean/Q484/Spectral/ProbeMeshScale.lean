import Q484.Spectral.ProbeGatherBound
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical

theorem probeMeshScale {S : Type} [Fintype S] [Nonempty S]
    (f : ProbeImage) (p : S → ℝ × ℝ) (o : ℝ × ℝ)
    {K : OrdinarySystem S} {d : ℝ} (normal : ProbeNormal f.cost p K d)
    (hconst : f.cost S (fun _ => o) (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = 0) :
    d ≤ ∑ i : S, cartesianLength o (p i) *
      (log (Fintype.card (i ∈ (Set.univ : Set S) → ZMod 2)) / log 2) := by
  have h := probeGatherBound f p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
    (fullDiagonal Set.univ (ZMod 2)) o (fullDiagonal_ne_zero _ _) hconst
  exact (normal.selector rfl).trans_le h

end Q484.Spectral
