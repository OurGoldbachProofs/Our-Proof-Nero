import Q484.Curve.MixedExistence

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))
    (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]

def mixedPointEquiv : P.points ≃+ (∀ j, (A j).points) where
  toFun x j := Additive.ofMul (x.toMul ≫ π j)
  invFun y := Additive.ofMul (Fan.IsLimit.lift h (fun j => (y j).toMul))
  left_inv x := by
    apply Additive.toMul.injective
    apply Fan.IsLimit.hom_ext h
    intro j
    exact Fan.IsLimit.fac h (fun i => x.toMul ≫ π i) j
  right_inv y := by
    funext j
    apply Additive.toMul.injective
    exact Fan.IsLimit.fac h (fun i => (y i).toMul) j
  map_add' x y := by
    funext j
    apply Additive.toMul.injective
    change (x.toMul * y.toMul) ≫ π j = (x.toMul ≫ π j) * (y.toMul ≫ π j)
    rw [MonObj.mul_comp]

private def transportMixed {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) [DistribMulAction G C] : DistribMulAction G B where
  smul g x := e.symm (g • e x)
  one_smul x := by
    change e.symm ((1 : G) • e x) = x
    rw [one_smul, e.symm_apply_apply]
  mul_smul g h x := by
    change e.symm ((g*h) • e x) = e.symm (g • e (e.symm (h • e x)))
    rw [mul_smul, e.apply_symm_apply]
  smul_zero g := by
    change e.symm (g • e 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add g x y := by
    change e.symm (g • e (x+y)) = e.symm (g • e x) + e.symm (g • e y)
    rw [map_add, smul_add, map_add]

def mixedAction : DistribMulAction G P.points :=
  transportMixed G (mixedPointEquiv A P π h)

theorem mixedAction_proj (σ : G) (x : P.points) (i : J) :
    letI := mixedAction A P π h G
    (σ • x).toMul ≫ π i =
      (σ • (Additive.ofMul (x.toMul ≫ π i) : (A i).points)).toMul := by
  let e := mixedPointEquiv A P π h
  exact congrArg Additive.toMul (congrFun (e.apply_symm_apply (σ • e x)) i)

end
end Q484.Curve
