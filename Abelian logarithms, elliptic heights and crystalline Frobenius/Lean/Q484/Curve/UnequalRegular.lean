import Mathlib

namespace Q484.Curve

/-- In a semisimple algebra, decompose 1 along the principal left ideal Ax. -/
theorem semisimple_inner_inverse {A : Type*} [Ring A] [IsSemisimpleRing A] (x : A) :
    ∃ y : A, x*y*x = x := by
  let f : A →ₗ[A] A :=
    { toFun := fun a => a*x
      map_add' := fun a b => add_mul a b x
      map_smul' := fun a b => mul_assoc a b x }
  obtain ⟨V,hV⟩ := exists_isCompl (LinearMap.range f)
  have h1 : (1 : A) ∈ LinearMap.range f ⊔ V := by rw [hV.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,⟨y,rfl⟩,v,hv,he⟩ := Submodule.mem_sup.mp h1
  have hs : x*y*x + x*v = x := by
    change y*x + v = 1 at he
    rw [mul_assoc,← mul_add,he,mul_one]
  have hzero : x*v = 0 := by
    have hmem : x*v ∈ LinearMap.range f := by
      refine ⟨1 - x*y, ?_⟩
      change (1 - x*y)*x = x*v
      rw [sub_mul,one_mul]; exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hs).symm
    exact (Submodule.disjoint_def.mp hV.disjoint) (x*v) hmem (V.smul_mem x hv)
  exact ⟨y, by rwa [hzero,add_zero] at hs⟩

end Q484.Curve
