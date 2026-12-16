import Q484.Local.DualTranslate
import Q484.Geometry.Zariski

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry

def dualLiftUnique {K : Type} [Field K] {X Y : Over (Spec (.of K))} (f : X ⟶ Y) : Prop :=
  ∀ (x : fieldSource K ⟶ X) (y : dualFieldSource K ⟶ Y),
    dualFieldZero K ≫ y = x ≫ f →
    ∃! z : dualFieldSource K ⟶ X, dualFieldZero K ≫ z = x ∧ z ≫ f = y

end Q484.Curve

