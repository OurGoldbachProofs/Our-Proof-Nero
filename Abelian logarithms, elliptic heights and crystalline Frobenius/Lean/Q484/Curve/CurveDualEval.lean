import Q484.Local.DualOpen

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Local

noncomputable section
variable {F : Type} [Field F]
set_option maxHeartbeats 1200000

def curveDualEval {Z : Scheme.{0}} (W : Z.Opens)
    (q : Spec (.of (DualNumber F)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W) : Γ(Z,W) →+* DualNumber F :=
  (q.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (.of (DualNumber F))).hom).hom


end
end Q484.Curve
