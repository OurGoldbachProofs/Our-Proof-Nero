import Q473Plus.Exact.TowerPeriod
import Q473Plus.Exact.ActualRecursion
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem corner_equiv_eval (S : Submodule ℚ_[p] (CornerEnd P))
    (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    (eq : T.toSubmodule = S.map (cornerEval P).toLinearMap) :
    ∃ E : T ≃ₗ[ℚ_[p]] S, (∀ x, cornerEval P (E x).val = x.val) ∧ ∀ x y, operatorBracket p (CornerEnd P)
      (E x).val (E y).val = (E ⁅x,y⁆).val := by
  have inj : Function.Injective (cornerEval P) := by
    intro x y h
    exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun h v)
  let f : S →ₗ[ℚ_[p]] T := ((cornerEval P).toLinearMap.comp S.subtype).codRestrict T.toSubmodule
    (by intro x;rw [eq];exact ⟨x.val,x.property,rfl⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · intro x
      have h : x.val ∈ T.toSubmodule := x.property
      rw [eq] at h
      obtain ⟨y,hy,e⟩ := h
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  let E := (LinearEquiv.ofBijective f bij).symm
  have ev (x : T) : cornerEval P (E x).val = x.val :=
    congrArg Subtype.val (E.symm_apply_apply x)
  refine ⟨E,ev,fun x y => inj ?_⟩
  change cornerEval P ((E x).val * (E y).val - (E y).val * (E x).val) = _
  rw [map_sub,map_mul,map_mul,ev,ev,ev]
  rfl
end Q473Plus.Exact
