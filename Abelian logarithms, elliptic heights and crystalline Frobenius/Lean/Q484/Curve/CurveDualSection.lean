import Q484.Curve.CurveDualPull
import Q484.Curve.CurvePointEval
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

include hx in
theorem curveDualSection (Z : Scheme.{0}) (W : Z.Opens)
    (Δ : X.left ⟶ Z) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (q : Spec (.of (DualNumber F)) ⟶ Z) (hq : dualZeroSection F ≫ q = x.left ≫ Δ) :
    ∃ v : Γ(Z,W) →+* DualNumber F,
      (∀ a, (v a).fst = curvePointEval X U x hx (Δ.appLE W U hΔ a)) ∧
      ∀ (Y : Scheme.{0}) (diff : Z ⟶ Y) (V : Y.Opens) (hD : W ≤ diff ⁻¹ᵁ V)
        (h' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V) (a : Γ(Y,V)),
        v (diff.appLE V W hD a) = curveDualEval V (q ≫ diff) h' a := by
  have hr : Set.range q ⊆ W := by
    apply dual_open_range
    rw [hq]
    rintro _ ⟨p,rfl⟩
    rw [show p = (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]
    exact hΔ hx
  have h : ⊤ ≤ q ⁻¹ᵁ W := fun p _ => hr (Set.mem_range_self p)
  refine ⟨curveDualEval W q h, ?_, fun Y diff V hD h' a =>
    curveDualEval_pull diff V W hD q h h' a⟩
  intro a
  exact (curveDualEval_fst W q h (x.left ≫ Δ) (hΔ hx) hq a).trans
    (sectionValue_pullLE Δ W U hΔ a x.left hx).symm

end
end Q484.Curve


