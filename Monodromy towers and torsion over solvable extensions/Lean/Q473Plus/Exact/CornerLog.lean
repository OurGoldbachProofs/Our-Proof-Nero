import Q473Plus.Exact.CornerAction
import Q473Plus.Exact.OperatorUltra
namespace Q473Plus.Exact
open Module Matrix Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable def cornerLog (proj : ∀ x, P (P x) = P x) (g : H) :=
  cornerMap P proj (matrixLog (operator_radius p (CornerEnd P)) (cornerAction H P g))

theorem corner_factor [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) :
    ∀ᶠ n in atTop, ∃ u : ↥(closedLevel H n) → Module.End ℤ_[p] (N → ℚ_[p]),
      (∀ i, (Submodule.map (P.restrictScalars ℤ_[p]) Lat).map (u i) =
        Submodule.map (P.restrictScalars ℤ_[p]) Lat) ∧
      ∀ i x, x ∈ Submodule.map (P.restrictScalars ℤ_[p]) Lat →
        cornerLog H P proj i.val x = rationalTranspose H i.val (u i x) - u i x := by
  letI : ProperSpace (CornerEnd P) := operator_proper (p := p) (V := LinearMap.range P)
  letI : IsUltrametricDist (CornerEnd P) := operator_ultra (p := p) (V := LinearMap.range P)
  exact tower_factor H (operator_radius p (CornerEnd P)) (cornerMap P proj)
    (corner_continuous P proj) (P.restrictScalars ℤ_[p]) rfl proj
    (cornerAction H P) (cornerAction_continuous H P) (cornerAction_fixed H P proj fixes)
    (cornerAction_lift H P proj comm)
end Q473Plus.Exact
