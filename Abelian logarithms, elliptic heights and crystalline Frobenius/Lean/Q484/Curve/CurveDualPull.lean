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

theorem curveDualEval_pull {Z Y : Scheme.{0}} (diff : Z ⟶ Y)
    (V : Y.Opens) (W : Z.Opens) (hD : W ≤ diff ⁻¹ᵁ V)
    (q : Spec (.of (DualNumber F)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W)
    (h' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V) (a : Γ(Y,V)) :
    curveDualEval W q h (diff.appLE V W hD a) = curveDualEval V (q ≫ diff) h' a :=
  congrArg (fun g : Γ(Y,V) ⟶ Γ(Spec (.of (DualNumber F)),⊤) =>
    (Scheme.ΓSpecIso (.of (DualNumber F))).hom (g a))
    (Scheme.Hom.appLE_comp_appLE q diff V W ⊤ hD h)

theorem curveDualEval_fst {Z : Scheme.{0}} (W : Z.Opens)
    (q : Spec (.of (DualNumber F)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W)
    (x : Spec (.of F) ⟶ Z) (hx : x (⊥ : PrimeSpectrum F) ∈ W)
    (he : dualZeroSection F ≫ q = x) (a : Γ(Z,W)) :
    (curveDualEval W q h a).fst = sectionValue W a x hx := by
  subst x
  have hh : ⊤ ≤ (dualZeroSection F) ⁻¹ᵁ ⊤ := by simp
  have ht : (dualZeroSection F).appLE ⊤ ⊤ hh = (dualZeroSection F).appTop :=
    Scheme.Hom.appLE_eq_app _ (U := ⊤)
  have hf (b : Γ(Spec (.of (DualNumber F)),⊤)) : ((Scheme.ΓSpecIso (.of (DualNumber F))).hom b).fst = (Scheme.ΓSpecIso (.of F)).hom ((dualZeroSection F).appTop b) := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom F F F).toRingHom)).symm
    b
  refine (hf (q.appLE W ⊤ h a)).trans ?_
  have hc := Scheme.Hom.appLE_comp_appLE (dualZeroSection F) q W ⊤ ⊤ h hh
  rw [ht] at hc
  exact congrArg (fun g : Γ(Z,W) ⟶ Γ(Spec (.of F),⊤) =>
    (Scheme.ΓSpecIso (.of F)).hom (g a)) hc

end
end Q484.Curve
