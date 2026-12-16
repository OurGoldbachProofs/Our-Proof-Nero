import Q484.Rank.PadicValues
import Q484.Geometry.Trivial
import Q484.Geometry.LocalNorm
import Q484.Local.AmbientInverse

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology

set_option maxHeartbeats 800000 in
theorem padicValues_injective (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {n : ℕ} (D : A.parameters (Fin n)) (hD : A.goodParameters D) :
    ∃ U ∈ 𝓝 (0 : A.pointsOver ℚ_[p]), Set.InjOn (padicValues A p D) U := by
  obtain ⟨s, _, _, hs, _, _, _⟩ :=
    Q484.Local.ambientInverse p A.trivialExtension D (local_norm p ℚ_[p]).2.1
      (A.trivial_goodParameters D hD)
  refine ⟨{x | s (padicValues A p D x) = x}, hs, ?_⟩
  intro x hx y hy h
  exact Eq.trans (Eq.symm hx) ((congrArg s h).trans hy)

end Q484.Rank
