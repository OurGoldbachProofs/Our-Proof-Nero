import Q484.JointCrystal.CurveFieldTorus
import Q484.Height.WeierstrassUnits

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.Height
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] weierstrassKernelUnits

variable {K L : Type} [Field K] [Field L] [Algebra K L] [GrpObj (schemeTorus K Unit)]
  [IsCommMonObj (schemeTorus K Unit)]
  (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
    schemeTorusPoints K F Unit (fun _ => x * y) =
      schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))

theorem curveFieldEquiv_galois (g : L ≃ₐ[K] L) (z : Additive Lˣ) :
    curveFieldEquiv mul L (Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom z.toMul)) =
      g • curveFieldEquiv mul L z := by
  exact congrArg Additive.ofMul
    (schemeTorusPoints_natural K L L Unit g.toAlgHom (fun _ => z.toMul)).symm

theorem curveFieldEquiv_map_galois {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i] (g : L ≃ₐ[K] L) (z : Additive Lˣ) :
    mapFieldPoints i (curveFieldEquiv mul L
      (Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom z.toMul))) =
      g • mapFieldPoints i (curveFieldEquiv mul L z) := by
  rw [curveFieldEquiv_galois, mapFieldPoints_smul]

theorem curveFieldEquiv_inc [DecidableEq L] (W : WeierstrassCurve.Affine K)
    {J : Type} {S : J → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, IsMonHom (i j)] :
    let incMap := fun j => (mapFieldPoints (L := L) (i j)).comp (curveFieldEquiv mul L).toAddMonoidHom
    ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z := by
  intro incMap l g j z
  exact curveFieldEquiv_map_galois mul (i j) g.val z

end
end Q484.JointCrystal
