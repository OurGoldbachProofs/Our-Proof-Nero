import Q484.Curve.CurveDualEval
import Q484.Geometry.AffineEval
import Q484.Geometry.Adapted
import Q484.Local.DualOpen

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
attribute [local instance] sectionAlgebra
noncomputable section
variable {F : Type} [Field F]
set_option maxHeartbeats 350000

variable (X : Over (Spec (.of F))) (U : X.left.Opens)
    (x : fieldSource F ⟶ X) (hx : pointSupport X x ∈ U)

theorem curveConstants_value (a : F) :
    sectionValue U (algebraMap F Γ(X.left,U) a) x.left hx = a := by
  have he : ⊤ ≤ x.left ⁻¹ᵁ U := by
    intro y _
    change x.left y ∈ U
    have hy : y = (⊥ : PrimeSpectrum F) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    rw [hy]
    exact hx
  have hw : x.left ≫ X.hom = 𝟙 (Spec (.of F)) := Over.w x
  have h : X.hom.appLE ⊤ U (by simp) ≫ x.left.appLE U ⊤ he =
      𝟙 (Γ(Spec (.of F), ⊤)) := by
    refine (Scheme.Hom.appLE_comp_appLE x.left X.hom ⊤ U ⊤ (by simp) he).trans ?_
    rw [hw]
    simp [Scheme.Hom.appLE]
    exact (Spec (.of F)).presheaf.map_id (Opposite.op ⊤)
  have ht : (Scheme.ΓSpecIso (.of F)).inv ≫
      (X.hom.appLE ⊤ U (by simp) ≫ x.left.appLE U ⊤ he) ≫
      (Scheme.ΓSpecIso (.of F)).hom = 𝟙 _ := by rw [h]; simp
  exact congrArg (fun f : CommRingCat.of F ⟶ CommRingCat.of F => f a) ht

def curvePointEval : Γ(X.left, U) →ₐ[F] F where
  toFun s := sectionValue U s x.left hx
  map_add' a b := by unfold sectionValue; rw [map_add, map_add]
  map_mul' a b := by unfold sectionValue; rw [map_mul, map_mul]
  map_one' := by unfold sectionValue; rw [map_one, map_one]
  map_zero' := by unfold sectionValue; rw [map_zero, map_zero]
  commutes' := curveConstants_value X U x hx

end
end Q484.Curve

