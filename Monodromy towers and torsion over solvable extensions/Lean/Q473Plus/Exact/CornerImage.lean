import Q473Plus.Exact.CornerEquiv
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
noncomputable def cornerExtension (proj : ∀ x, P (P x) = P x) :
    CornerEnd P →ₗ[ℤ_[p]] Module.End ℤ_[p] (N → ℚ_[p]) where
  toFun := cornerMap P proj
  map_add' := map_add _
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change ((c : ℚ_[p]) • (x (P.rangeRestrict v))).val = c • (x (P.rangeRestrict v)).val
    rfl

theorem corner_image (proj : ∀ x, P (P x) = P x) (n : ℕ) :
    (cornerIntegral H P n).map (cornerExtension P proj) =
      Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n) := by
  rw [cornerIntegral, Submodule.map_span, Set.image_image]
  rfl
end Q473Plus.Exact
