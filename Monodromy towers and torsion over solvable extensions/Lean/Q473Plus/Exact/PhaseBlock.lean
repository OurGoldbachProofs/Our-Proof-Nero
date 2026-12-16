import Q473Plus.Exact.PhaseOperators
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
variable (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    [LieAlgebra.IsSemisimple ℚ_[p] T]
local notation "Idx" => SimpleIndex ℚ_[p] T

noncomputable def phaseAction : T →ₗ[ℚ_[p]] Module.End ℚ_[p] (N → ℚ_[p]) :=
  (extendOperator P).comp T.toSubmodule.subtype

noncomputable def phaseBlock (i : Option Idx) : T →ₗ[ℚ_[p]] Module.End ℚ_[p] (N → ℚ_[p]) :=
  match i with
  | none => 0
  | some j => (phaseAction P T).comp (atomProj j)

noncomputable def phaseProject (i : Option Idx) : Module.End ℚ_[p] T :=
  match i with
  | none => 0
  | some j => atomProj j

theorem phase_orth [DecidableEq (Option Idx)] (i l : Option Idx) (y : T) :
    phaseBlock P T l (phaseProject P T i y) = if l = i then phaseBlock P T i y else 0 := by
  cases i with
  | none => simp [phaseBlock,phaseProject]
  | some i =>
    have hi : atomProj i y ∈ i.val :=
      (i.val.toSubmodule.projectionOnto _ (atom_compl i) y).property
    cases l with
    | none => simp [phaseBlock]
    | some l =>
      by_cases h : l = i
      · subst l
        simp [phaseBlock,phaseProject,atom_left i hi]
      · simp [phaseBlock,phaseProject,h,atom_other h hi]

theorem phase_ideal (proj : ∀ x, P (P x) = P x) (i : Option Idx) (x y : T) :
    phaseAction P T x * phaseBlock P T i y - phaseBlock P T i y * phaseAction P T x ∈
      LinearMap.range (phaseBlock P T i) := by
  refine ⟨⁅x,y⁆,?_⟩
  cases i with
  | none => simp [phaseBlock]
  | some i =>
    change extendOperator P (atomProj i ⁅x,y⁆).val =
      extendOperator P x.val * extendOperator P (atomProj i y).val -
        extendOperator P (atomProj i y).val * extendOperator P x.val
    rw [atom_ad,← extend_mul P proj,← extend_mul P proj,← map_sub]
    rfl
end Q473Plus.Exact
