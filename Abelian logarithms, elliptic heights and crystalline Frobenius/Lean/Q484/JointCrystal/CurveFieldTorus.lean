import Q484.Mixed.SchemeTorus
import Q484.JointCrystal.CurveMixedChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [GrpObj (schemeTorus K Unit)]
  [IsCommMonObj (schemeTorus K Unit)]
  {G A : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  (inc : schemeTorus K Unit ⟶ G) [IsMonHom inc]

structure CurveFieldTorusLaw (K : Type) [Field K] [GrpObj (schemeTorus K Unit)] : Prop where
  one : ∀ (F : Type) [Field F] [Algebra K F],
    schemeTorusPoints K F Unit (fun _ => 1) = 1
  mul : ∀ (F : Type) [Field F] [Algebra K F] (t u : Fˣ),
    schemeTorusPoints K F Unit (fun _ => t * u) =
      schemeTorusPoints K F Unit (fun _ => t) * schemeTorusPoints K F Unit (fun _ => u)

variable (law : CurveFieldTorusLaw K) (F : Type) [Field F] [Algebra K F]

def curveFieldTorus (inc : schemeTorus K Unit ⟶ G) [IsMonHom inc]
    (law : CurveFieldTorusLaw K) (F : Type) [Field F] [Algebra K F] :
    Additive Fˣ →+ fieldRows G F where
  toFun t := Additive.ofMul (schemeTorusPoints K F Unit (fun _ => t.toMul) ≫ inc)
  map_zero' := congrArg Additive.ofMul (by
    change schemeTorusPoints K F Unit (fun _ => 1) ≫ inc = 1
    rw [law.one, MonObj.one_comp])
  map_add' t u := congrArg Additive.ofMul (by
    change schemeTorusPoints K F Unit (fun _ => t.toMul * u.toMul) ≫ inc =
      (schemeTorusPoints K F Unit (fun _ => t.toMul) ≫ inc) *
      (schemeTorusPoints K F Unit (fun _ => u.toMul) ≫ inc)
    rw [law.mul, MonObj.mul_comp])

theorem curveFieldTorus_exact (p : G ⟶ A) [IsMonHom p]
    (src : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ inc = a) :
    (mapFieldPoints (L := F) p).ker ≤ (curveFieldTorus inc law F).range := by
  intro x hx
  obtain ⟨b,hb⟩ := src _ x.toMul (show x.toMul ≫ p = 1 from hx)
  obtain ⟨w,hw⟩ := (schemeTorusPoints K F Unit).surjective b
  refine ⟨Additive.ofMul (w ()), ?_⟩
  change Additive.ofMul (schemeTorusPoints K F Unit (fun _ => w ()) ≫ inc) = x
  rw [show (fun _ : Unit => w ()) = w by funext i; cases i; rfl, hw, hb]
  rfl

theorem curveFieldTorus_natural (L : Type) [Field L] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] (t : Additive Fˣ) :
    towerPoints K F L G (curveFieldTorus inc law F t) =
      curveFieldTorus inc law L (curveUnitsHom (algebraMap F L) t) := by
  change Additive.ofMul (towerArrow K F L ≫
    (schemeTorusPoints K F Unit (fun _ => t.toMul) ≫ inc)) =
    Additive.ofMul (schemeTorusPoints K L Unit
      (fun _ => Units.map (algebraMap F L).toMonoidHom t.toMul) ≫ inc)
  rw [← Category.assoc]
  exact congrArg (fun b : algebraSpec K L ⟶ schemeTorus K Unit => Additive.ofMul (b ≫ inc))
    (schemeTorusPoints_natural K F L Unit (IsScalarTower.toAlgHom K F L) (fun _ => t.toMul))

variable (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
    schemeTorusPoints K F Unit (fun _ => x * y) =
      schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))

def curveFieldEquiv (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
    schemeTorusPoints K F Unit (fun _ => x * y) =
      schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y)) (F : Type) [Field F] [Algebra K F] :
    Additive Fˣ ≃+ fieldRows (schemeTorus K Unit) F where
  toFun t := Additive.ofMul (schemeTorusPoints K F Unit (fun _ => t.toMul))
  invFun b := Additive.ofMul ((schemeTorusPoints K F Unit).symm b.toMul ())
  left_inv t := congrArg Additive.ofMul
    (congrFun ((schemeTorusPoints K F Unit).symm_apply_apply (fun _ => t.toMul)) ())
  right_inv b := by
    let w := (schemeTorusPoints K F Unit).symm b.toMul
    have hw : (fun _ : Unit => w ()) = w := by funext i; cases i; rfl
    change Additive.ofMul (schemeTorusPoints K F Unit (fun _ => w ())) = b
    rw [hw]
    exact congrArg Additive.ofMul ((schemeTorusPoints K F Unit).apply_symm_apply b.toMul)
  map_add' t u := congrArg Additive.ofMul (mul F t.toMul u.toMul)

theorem curveFieldEquiv_nat (L : Type) [Field L] [Algebra K L]
    (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] (t : Additive Fˣ) :
    towerPoints K F L (schemeTorus K Unit) (curveFieldEquiv mul F t) =
      curveFieldEquiv mul L (curveUnitsHom (algebraMap F L) t) := by
  exact congrArg Additive.ofMul
    (schemeTorusPoints_natural K F L Unit (IsScalarTower.toAlgHom K F L) (fun _ => t.toMul))

end
end Q484.JointCrystal
