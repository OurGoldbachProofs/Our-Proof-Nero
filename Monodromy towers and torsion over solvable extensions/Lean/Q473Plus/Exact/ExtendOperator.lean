import Q473Plus.Exact.CornerImage
import Q473Plus.Exact.PhasePresentation
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
noncomputable def extendOperator :
    Module.End ℚ_[p] (LinearMap.range P) →ₗ[ℚ_[p]] Module.End ℚ_[p] (N → ℚ_[p]) where
  toFun a := (LinearMap.range P).subtype.comp (a.comp P.rangeRestrict)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem extend_mul (proj : ∀ x, P (P x) = P x)
    (a b : Module.End ℚ_[p] (LinearMap.range P)) :
    extendOperator P (a*b) = extendOperator P a * extendOperator P b := by
  apply LinearMap.ext
  intro x
  have h (y : LinearMap.range P) : P.rangeRestrict y.val = y :=
    Subtype.ext (corner_fix P y proj)
  change (a (b (P.rangeRestrict x))).val =
    (a (P.rangeRestrict (b (P.rangeRestrict x)).val)).val
  rw [h]

theorem extend_span (proj : ∀ x, P (P x) = P x) {J : Type} (w : J → CornerEnd P) :
    (Submodule.span ℤ_[p] (Set.range w)).map (cornerExtension P proj) =
      Submodule.span ℤ_[p] (Set.range fun j =>
        (extendOperator P (cornerEval P (w j))).restrictScalars ℤ_[p]) := by
  rw [Submodule.map_span,← Set.range_comp]
  rfl
end Q473Plus.Exact
