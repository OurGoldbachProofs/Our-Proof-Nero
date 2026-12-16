import Q484.Geometry.Abelian
import Q484.Geometry.Galois

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
  {I : Type} (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

include h in
/-- The universal property of the rational power on field-valued points. -/
noncomputable def powerEquiv : P.pointsOver K ≃+ (I → A.pointsOver K) where
  toFun x i := mapFieldPoints (π i) x
  invFun y := Additive.ofMul (Fan.IsLimit.lift h (fun i => (y i).toMul))
  left_inv x := by
    apply congrArg Additive.ofMul
    exact Fan.IsLimit.hom_ext h _ _ (fun i =>
      Fan.IsLimit.fac h (fun j => x.toMul ≫ π j) i)
  right_inv y := by
    funext i
    exact congrArg Additive.ofMul (Fan.IsLimit.fac h (fun j => (y j).toMul) i)
  map_add' x y := by
    funext i
    exact map_add (mapFieldPoints (π i)) x y

theorem powerEquiv_smul (σ : K ≃ₐ[ℚ] K) (x : P.pointsOver K) :
    powerEquiv A P K π h (σ • x) = σ • powerEquiv A P K π h x := by
  funext i
  exact mapFieldPoints_smul (π i) σ x

theorem powerEquiv_symm_smul (σ : K ≃ₐ[ℚ] K) (y : I → A.pointsOver K) :
    (powerEquiv A P K π h).symm (σ • y) = σ • (powerEquiv A P K π h).symm y := by
  apply (powerEquiv A P K π h).injective
  rw [AddEquiv.apply_symm_apply, powerEquiv_smul, AddEquiv.apply_symm_apply]

end Q484.Rank
