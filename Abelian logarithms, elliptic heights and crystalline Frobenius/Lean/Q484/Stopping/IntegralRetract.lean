import Q484.Main.StageLattice

namespace Q484.Stopping

open Q484.Main

/-- The image of the integral equation map is finitely generated and
torsion free, even when the family of equations is infinite. -/
theorem integral_retract {κ : Type} [Fintype κ] (F : Set (κ → ℤ)) :
    ∃ r : (κ → ℤ) →ₗ[ℤ] integralSolutions F, ∀ x : integralSolutions F, r x.val = x := by
  classical
  let q : (κ → ℤ) →ₗ[ℤ] (F → ℤ) :=
    { toFun := fun x f => ∑ k, f.val k * x k
      map_add' := by
        intro x y
        funext f
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have ker (x : κ → ℤ) : q.rangeRestrict x = 0 ↔ x ∈ integralSolutions F := by
    rw [integralSolutions_iff]
    constructor
    · intro h f hf
      exact congrArg (fun y : q.range => y.val ⟨f,hf⟩) h
    · intro h
      exact Subtype.ext (funext fun f => h f.val f.property)
  have onto : Function.Surjective q.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  let _ : Module.Finite ℤ q.range := Module.Finite.of_surjective q.rangeRestrict onto
  let _ : Module.Free ℤ q.range := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  let p : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) := LinearMap.id - s.comp q.rangeRestrict
  have mem (x : κ → ℤ) : p x ∈ integralSolutions F := by
    apply (ker _).mp
    change q.rangeRestrict (x - s (q.rangeRestrict x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs (q.rangeRestrict x)).symm
  refine ⟨p.codRestrict (integralSolutions F) mem, ?_⟩
  intro x
  apply Subtype.ext
  change x.val - s (q.rangeRestrict x.val) = x.val
  rw [(ker x.val).mpr x.property, map_zero, sub_zero]

end Q484.Stopping
