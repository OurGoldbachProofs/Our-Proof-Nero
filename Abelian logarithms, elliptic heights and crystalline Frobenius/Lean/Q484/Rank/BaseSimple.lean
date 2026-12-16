import Q484.Rank.BaseAction
import Q484.Rank.BaseNoetherian
import Q484.Rank.BaseClosed
import Q484.Rank.BaseInjective
import Q484.Rank.BaseGalois
import Q484.Rank.SimpleEnd

namespace Q484.Rank
open Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

/-- Simplicity over the ground field in geometric point language.
The closed sets use the scheme after base change, and only subgroups
stable under the full Galois action enter the test. -/
def simpleOnGeometricSubgroups : Prop :=
  letI := baseTopology A K
  ∀ H : AddSubgroup (A.pointsOver K), IsClosed (H : Set (A.pointsOver K)) →
    IsConnected (H : Set (A.pointsOver K)) →
    (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ H, σ • y ∈ H) → H = ⊥ ∨ H = ⊤

theorem base_points_noetherian :
    letI := baseTopology A K
    NoetherianSpace (A.pointsOver K) := by
  letI := baseTopology A K
  letI := baseNoetherian A K
  exact Topology.IsInducing.noetherianSpace (i := baseSupport A K) ⟨rfl⟩

theorem base_kernel_closed (s : endRing A K) :
    letI := baseTopology A K
    IsClosed (s.val.ker : Set (A.pointsOver K)) := by
  letI := baseTopology A K
  letI := baseTopology_t1_of_injective A K (baseSupport_injective A K)
  exact (isClosed_singleton (x := (0 : A.pointsOver K))).preimage
    (base_end_continuous A K s)

theorem base_finite_kernel (simple : simpleOnGeometricSubgroups A K) :
    ∀ s : endRing A K, s ≠ 0 → Finite s.val.ker := by
  letI := baseTopology A K
  letI := base_points_noetherian A K
  exact endRing_finite_ker_of_simple A K (base_translate A K) (base_neg A K)
    (base_galois_continuous A K) simple (base_kernel_closed A K)

end Q484.Rank
