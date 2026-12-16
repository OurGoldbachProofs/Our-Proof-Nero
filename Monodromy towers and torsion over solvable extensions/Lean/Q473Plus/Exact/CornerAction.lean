import Q473Plus.Exact.Corner
import Q473Plus.Exact.WeightUniformRadius
namespace Q473Plus.Exact
open Module Matrix Filter Topology NormedSpace Q473Plus.Cad
open scoped NNReal ENNReal
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
variable (P : Module.End ℚ_[p] (N → ℚ_[p]))

noncomputable def cornerLinear : Matrix N N ℚ_[p] →ₗ[ℚ_[p]] CornerEnd P where
  toFun M := (P.rangeRestrict.comp ((Matrix.toLin' M).comp
    (LinearMap.range P).subtype)).toContinuousLinearMap
  map_add' M B := by
    apply ContinuousLinearMap.ext
    intro x
    change P.rangeRestrict ((M+B) *ᵥ x.val) = _
    rw [add_mulVec,map_add]
    rfl
  map_smul' c M := by
    apply ContinuousLinearMap.ext
    intro x
    change P.rangeRestrict ((c • M) *ᵥ x.val) = _
    rw [Matrix.smul_mulVec,map_smul]
    rfl

noncomputable def cornerAction (g : H) : CornerEnd P :=
  cornerLinear P (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix g.val.val)ᵀ)

theorem cornerAction_continuous : Continuous (cornerAction H P) := by
  apply (cornerLinear P).continuous_of_finiteDimensional.comp
  apply continuous_matrix
  intro i j
  have c : Continuous (fun z : H => z.val.val) := Units.continuous_val.comp continuous_subtype_val
  exact continuous_subtype_val.comp (c.matrix_elem j i)

theorem cornerAction_fixed (proj : ∀ x, P (P x) = P x)
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (g : H) (hg : g ∈ ⋂ n, closedLevel H n) : cornerAction H P g = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change P (rationalTranspose H g x.val) = x.val
  have h := fixes g hg x.val
  rw [corner_fix P x proj] at h
  rw [h,corner_fix P x proj]

theorem cornerAction_lift (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (g : H) (x : N → ℚ_[p]) :
    cornerMap P proj (cornerAction H P g) x = rationalTranspose H g (P x) := by
  change P (rationalTranspose H g (P x)) = _
  rw [comm,proj]

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
theorem operator_radius (p : ℕ) [Fact p.Prime] (A : Type) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] : 0 < (expSeries ℚ_[p] A).radius := by
  apply lt_of_lt_of_le _ (Words.weight_radius p _)
  have hp := (Fact.out : p.Prime).pos
  positivity
end Q473Plus.Exact
