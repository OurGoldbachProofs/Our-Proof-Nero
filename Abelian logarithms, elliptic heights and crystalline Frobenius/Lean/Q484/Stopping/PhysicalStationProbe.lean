import Q484.Stopping.PhysicalStation
import Q484.Tensor.ProbeSmallPlanar
import Q484.Tensor.ProbeFiniteExtension

namespace Q484.Stopping
open Q484.Tensor Q484.Spectral Q484.Smooth Real
open scoped Classical
set_option maxHeartbeats 3000000

theorem physical_station_probe (targets : Set ImageTarget)
    (ordinary : ∀ T ∈ targets, ProbeTargetData T)
    (separated : ∀ T ∈ targets, ∀ a b, T.dist a b ≤ 0 → a = b)
    (extend : ∀ T ∈ targets, ∀ (s : Set (ℝ × ℝ)), s.Finite → ∀ y : ↥s → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength i.val j.val) →
      ∃ p : ℝ × ℝ → T.Y, (∀ i : ↥s, p i.val = y i) ∧
        ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v)
    (law : ProbeFlatLaw) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {H m₀ N s₀ U : ℕ}
    [Nonempty (sliceData H m₀ N s₀)] (hu : 40 ≤ U) (hs : 0 < m₀*s₀)
    (hsize : H*N^m₀ ≤ 2^(U/2)) :
    Nonempty (ProbeIndex Q484.Tensor.δ) ∧
    ∃ family : StationFamily (m₀*s₀) (U:ℝ) (ProbeIndex Q484.Tensor.δ),
      0 < U^100 ∧
      log (Fintype.card (sliceData H m₀ N s₀)) / log 2 ≤ (U:ℝ) ∧
      (U:ℝ)^100 ≤ ((U^100:ℕ):ℝ) ∧ ((U^100:ℕ):ℝ) ≤ 2 * (U:ℝ)^100 ∧
      family.diagonals (Fintype.card (sliceData H m₀ N s₀)) (U^100) ∧
      family.comparison (Fintype.card (sliceData H m₀ N s₀)) (U^100) ∧
      (∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v}) ∧
      (∀ p q r v, family.Δ {p,q,r,v} ≤
        cartesianLength p q + cartesianLength q r + cartesianLength r v) ∧
      family.localExtension ∧ family.wireValues := by
  let P := probeSmallPlanar targets ordinary
    (fun T ht => probeFiniteExtension T (separated T ht) (extend T ht)) law flux seed
  exact ⟨P.inhabitedSystems, physical_station (s₀ := s₀) P hu hs hsize⟩

end Q484.Stopping
#print axioms Q484.Stopping.physical_station_probe
