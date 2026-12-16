import Q473Plus.Exact.AtomPeriod
import Q473Plus.Exact.TransposeOpen
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R] (b : Basis R ℚ_[p] V)

theorem integral_box :
    ∃ P : Submodule ℤ_[p] V, (P : Set V) ∈ 𝓝 0 ∧ IsCompact (P : Set V) ∧
      Nonempty ((R → ℤ_[p]) ≃L[ℤ_[p]] P) ∧ ∀ x, (∀ j, ‖b.coord j x‖ ≤ 1) → x ∈ P := by
  let f := b.equivFun
  let P := (LinearMap.range integralInclusion).comap (f.toLinearMap.restrictScalars ℤ_[p])
  have bound (x : P) (j : R) : ‖f x.val j‖ ≤ 1 := by
    obtain ⟨z,hz⟩ := x.property
    change integralInclusion z = f x.val at hz
    rw [← hz]
    exact (z j).property
  let e : (R → ℤ_[p]) ≃L[ℤ_[p]] P := {
    toFun := fun z => ⟨f.symm (integralInclusion z),z,(f.apply_symm_apply _).symm⟩
    invFun := fun x j => ⟨f x.val j,bound x j⟩
    left_inv := by intro z;funext j;apply Subtype.ext;exact congrFun (f.apply_symm_apply _) j
    right_inv := by intro x;apply Subtype.ext;exact f.symm_apply_apply _
    map_add' := by intro x y;apply Subtype.ext; simp
    map_smul' := by
      intro c z
      apply Subtype.ext
      change f.symm (integralInclusion (c • z)) = c • f.symm (integralInclusion z)
      rw [map_smul,← IsScalarTower.algebraMap_smul ℚ_[p] c, map_smul, IsScalarTower.algebraMap_smul]
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact f.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
    continuous_invFun := by
      apply continuous_pi
      intro j
      apply Continuous.subtype_mk
      exact (continuous_apply j).comp (f.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) }
  haveI : CompactSpace P := e.toHomeomorph.compactSpace
  have box (x : V) (h : ∀ j, ‖b.coord j x‖ ≤ 1) : x ∈ P :=
    ⟨fun j => ⟨f x j,h j⟩,rfl⟩
  refine ⟨P,?_,isCompact_iff_compactSpace.mpr inferInstance,⟨e⟩,box⟩
  have small (j : R) : ∀ᶠ x in 𝓝 (0 : V), ‖b.coord j x‖ ≤ 1 := by
    have t := (b.coord j).continuous_of_finiteDimensional.norm.tendsto (0 : V)
    rw [map_zero,norm_zero] at t
    exact (t.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h
  exact (eventually_all.mpr small).mono box
end Q473Plus.Exact
