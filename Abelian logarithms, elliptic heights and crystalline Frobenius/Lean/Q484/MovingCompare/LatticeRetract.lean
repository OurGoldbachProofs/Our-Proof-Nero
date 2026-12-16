import Q484.MovingCompare.Spaces

namespace Q484.MovingCompare

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem lattice_retract {ι : Type} [Fintype ι] (W : Submodule ℚ (ι → ℚ)) :
    ∃ r : (ι → ℤ) →ₗ[ℤ] (lattice W), ∀ x : lattice W, r x.val = x := by
  classical
  let cast : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun x i => (x i : ℚ)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro a x; funext i; simp }
  let q := (W.mkQ.restrictScalars ℤ).comp cast
  have ker (x : ι → ℤ) : q.rangeRestrict x = 0 ↔ x ∈ lattice W := by
    have h : q.rangeRestrict x = 0 ↔ q x = 0 :=
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [h]
    exact Submodule.Quotient.mk_eq_zero W
  have onto : Function.Surjective q.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have : Module.IsTorsionFree ℤ q.range := by
    constructor
    intro a ha x y he
    have hn : (a : ℚ) ≠ 0 := by
      exact_mod_cast (isRegular_iff_ne_zero.mp ha)
    have hxy : a • x.val = a • y.val := congrArg Subtype.val he
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hxy
    apply Subtype.ext
    simpa only [inv_smul_smul₀ hn] using
      congrArg (fun z : (ι → ℚ) ⧸ W => (a : ℚ)⁻¹ • z) hxy
  have : Module.Finite ℤ q.range := Module.Finite.of_surjective q.rangeRestrict onto
  have : Module.Free ℤ q.range := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - s.comp q.rangeRestrict
  have mem (x : ι → ℤ) : p x ∈ lattice W := by
    apply (ker _).mp
    change q.rangeRestrict (x - s (q.rangeRestrict x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs (q.rangeRestrict x)).symm
  refine ⟨p.codRestrict (lattice W) mem, ?_⟩
  intro x
  apply Subtype.ext
  change x.val - s (q.rangeRestrict x.val) = x.val
  rw [(ker x.val).mpr x.property, map_zero, sub_zero]

end Q484.MovingCompare
