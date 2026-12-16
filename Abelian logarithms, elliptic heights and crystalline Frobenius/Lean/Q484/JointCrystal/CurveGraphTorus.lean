import Q484.Geometry.Points
import Q484.AddSection.Eval
import Q484.Mixed.SchemeTorus

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddSection Q484.Mixed
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] (U : Over (Spec (.of K))) [IsAffine U.left]

def curveGraphAffineIso : algebraSpec K Γ(U.left, ⊤) ≅ U :=
  Over.isoMk U.left.isoSpec.symm (by
    have h := sectionAlgebra_fromSpec (A := U) ⊤ (isAffineOpen_top U.left)
    rw [IsAffineOpen.fromSpec_top] at h
    exact h)

def curveGraphTorus : Γ(U.left, ⊤)ˣ ≃ (U ⟶ schemeTorus K Unit) where
  toFun g := (curveGraphAffineIso U).inv ≫
    schemeTorusPoints K Γ(U.left, ⊤) Unit (fun _ => g)
  invFun f := (schemeTorusPoints K Γ(U.left, ⊤) Unit).symm
    ((curveGraphAffineIso U).hom ≫ f) ()
  left_inv g := by
    dsimp only
    rw [Iso.hom_inv_id_assoc, Equiv.symm_apply_apply]
  right_inv f := by
    let x := (schemeTorusPoints K Γ(U.left, ⊤) Unit).symm ((curveGraphAffineIso U).hom ≫ f)
    have hx : (fun _ : Unit => x ()) = x := by funext i; cases i; rfl
    change (curveGraphAffineIso U).inv ≫ schemeTorusPoints K Γ(U.left, ⊤) Unit
      (fun _ => x ()) = f
    rw [hx]
    unfold x
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

theorem curveGraphTorus_natural {L : Type} [Field L] [Algebra K L]
    (u : Over.mk (fieldSpecMap K L) ⟶ U) (g : Γ(U.left, ⊤)ˣ) :
    u ≫ curveGraphTorus U g =
      schemeTorusPoints K L Unit (fun _ => Units.map (ev u).toMonoidHom g) := by
  have hu : algebraSpecPoint K Γ(U.left, ⊤) L (ev u) ≫ (curveGraphAffineIso U).hom = u := by
    apply Over.OverMorphism.ext
    change Spec.map (u.left.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) ≫ U.left.isoSpec.inv =
      u.left
    rw [Spec.map_comp, Category.assoc]
    have h := IsAffineOpen.SpecMap_appLE_fromSpec (X := Spec (.of L)) u.left
      (isAffineOpen_top U.left) (isAffineOpen_top (Spec (.of L))) (show ⊤ ≤ u.left ⁻¹ᵁ ⊤ from le_rfl)
    rw [IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_top] at h
    erw [Scheme.Hom.appLE_eq_app u.left (U := ⊤)] at h
    erw [h, ← Scheme.isoSpec_Spec_hom]
    exact Iso.hom_inv_id_assoc _ _
  change u ≫ (curveGraphAffineIso U).inv ≫
    schemeTorusPoints K Γ(U.left, ⊤) Unit (fun _ => g) = _
  have he : u ≫ (curveGraphAffineIso U).inv = algebraSpecPoint K Γ(U.left, ⊤) L (ev u) := by
    apply (cancel_mono (curveGraphAffineIso U).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,hu]
  rw [← Category.assoc,he]
  exact schemeTorusPoints_natural K Γ(U.left, ⊤) L Unit (ev u) (fun _ => g)

variable [GrpObj (schemeTorus K Unit)]

theorem curveGraphTorus_one
    (one : ∀ (F : Type) [CommRing F] [Algebra K F],
      schemeTorusPoints K F Unit (fun _ => 1) = 1) :
    curveGraphTorus U 1 = 1 := by
  change (curveGraphAffineIso U).inv ≫
    schemeTorusPoints K Γ(U.left, ⊤) Unit (fun _ => 1) = _
  rw [one]
  exact MonObj.comp_one (M := schemeTorus K Unit) _

theorem curveGraphTorus_mul
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (g h : Γ(U.left, ⊤)ˣ) :
    curveGraphTorus U (g * h) = curveGraphTorus U g * curveGraphTorus U h := by
  change (curveGraphAffineIso U).inv ≫
    schemeTorusPoints K Γ(U.left, ⊤) Unit (fun _ => g * h) = _
  rw [mul]
  exact MonObj.comp_mul (curveGraphAffineIso U).inv _ _

variable [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))

def curveGraphTorusAdd :
    Additive (Γ(U.left, ⊤)ˣ) ≃+ schemePoints (schemeTorus K Unit) U where
  toFun x := Additive.ofMul (curveGraphTorus U x.toMul)
  invFun y := Additive.ofMul ((curveGraphTorus U).symm y.toMul)
  left_inv x := congrArg Additive.ofMul ((curveGraphTorus U).symm_apply_apply x.toMul)
  right_inv y := congrArg Additive.ofMul ((curveGraphTorus U).apply_symm_apply y.toMul)
  map_add' x y := congrArg Additive.ofMul (curveGraphTorus_mul U mul x.toMul y.toMul)

theorem curveGraphTorus_ev {F : Type} [Field F] [Algebra K F]
    (u : Over.mk (fieldSpecMap K F) ⟶ U) (g : Γ(U.left, ⊤)ˣ) :
    restrictPoints (schemeTorus K Unit) u (curveGraphTorusAdd U mul (Additive.ofMul g)) =
      Additive.ofMul (schemeTorusPoints K F Unit (fun _ => Units.map (ev u).toMonoidHom g)) :=
  congrArg Additive.ofMul (curveGraphTorus_natural U u g)

end
end Q484.JointCrystal
