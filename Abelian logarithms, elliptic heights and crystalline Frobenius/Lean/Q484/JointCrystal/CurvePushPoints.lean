import Q484.JointCrystal.CurveMixedChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry

variable {K : Type} [Field K] {X A T : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj A] [IsCommMonObj A]
  [GrpObj T] [IsCommMonObj T]

noncomputable def curvePushPoints (p : X ⟶ A) [IsMonHom p] (U : Over (Spec (.of K))) :
    schemePoints X U →+ schemePoints A U where
  toFun x := Additive.ofMul (x.toMul ≫ p)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := U) p)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul p)

theorem curve_push_exact
    (p : X ⟶ A) [IsMonHom p] (i : T ⟶ X) [IsMonHom i]
    (ex : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ i = a)
    (U : Over (Spec (.of K))) {V : Type} [AddCommGroup V]
    (t : V ≃+ schemePoints T U) :
    (curvePushPoints p U).ker ≤ ((curvePushPoints i U).comp t.toAddMonoidHom).range := by
  intro a ha
  obtain ⟨b,hb⟩ := ex U a.toMul (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp ha))
  refine ⟨t.symm (Additive.ofMul b),?_⟩
  change curvePushPoints i U (t (t.symm (Additive.ofMul b))) = a
  rw [t.apply_symm_apply]
  exact congrArg Additive.ofMul hb

theorem curve_push_natural (i : T ⟶ X) [IsMonHom i]
    {U V : Over (Spec (.of K))} (u : V ⟶ U)
    (x : schemePoints T U) :
    restrictPoints X u (curvePushPoints i U x) =
      curvePushPoints i V (restrictPoints T u x) :=
  congrArg Additive.ofMul (Category.assoc u x.toMul i).symm

end Q484.JointCrystal
