import Q473Plus.Exact.PhasePresentation
import Q473Plus.Exact.ActualPeriod
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
attribute [local instance] cornerTower
def CornerPresentation (S : Submodule ℚ_[p] (CornerEnd P)) : Prop :=
  ∃ (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    (_semi : LieAlgebra.IsSemisimple ℚ_[p] T) (_fin : Fintype (SimpleIndex ℚ_[p] T))
    (E : ↥T ≃ₗ[ℚ_[p]] S), (∀ x : T, cornerEval P (E x).val = x.val) ∧
    PhasePresentation (p := p) (W := CornerEnd P) (A := ↥T) S E (cornerIntegral H P)
theorem corner_presentation [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (S : Submodule ℚ_[p] (CornerEnd P)) (per : CornerPeriodic H P S)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p]
      ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S) :
    CornerPresentation H P S := by
  obtain ⟨T,semi,fin,E,ev,h⟩ := per
  refine ⟨T,semi,fin,E,ev,?_⟩
  refine phase_presentation (A := ↥T) (W := CornerEnd P) (p := p) S E
    (fun n => (matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n)
    ?_ span h
  intro U hu
  filter_upwards [corner_shrink H P proj comm fixes _
    (matrixLog_tendsto (operator_radius p (CornerEnd P)) hu)] with n hn
  rintro _ ⟨g,hg,rfl⟩
  have hh := hn g⁻¹ ((towerGroup H n).inv_mem hg)
  change matrixLog _ (cornerAction H P (g⁻¹)⁻¹) ∈ U at hh
  rw [inv_inv] at hh
  exact hh
end Q473Plus.Exact
