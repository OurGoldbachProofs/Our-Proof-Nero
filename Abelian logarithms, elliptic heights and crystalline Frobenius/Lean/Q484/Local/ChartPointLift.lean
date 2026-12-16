import Q484.Local.ClosedPointLift
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
variable {I K L : Type} [Field K] [NormedField L] [Algebra K L]
  {E A : Over (Spec (.of K))} (j : E ⟶ A) [IsClosedImmersion j.left]
  (f : A.left ⟶ space I K) (i : I)
  (hr : Set.range j.left = (↑(f ⁻¹ᵁ U K i) : Set A.left)ᶜ)

include hr in
theorem chartPointLift (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    (∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔
      ¬ Main.inChart (x.left ≫ f) i := by
  rw [← closedPointLift j x, hr]
  rfl

include hr in
theorem chartPointLift_zero (x : Over.mk (fieldSpecMap K L) ⟶ A)
    {z : I → L} (hz : Main.Normalized (x.left ≫ f) z) :
    (∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔ z i = 0 := by
  rw [chartPointLift j f i hr x, ← hz.mem i, not_ne_iff]

include hr in
theorem chartPointLift_affine (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (k : I) (hk : Main.inChart (x.left ≫ f) k) :
    (∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔
      Main.affineCoord (x.left ≫ f) k hk i = 0 := by
  rw [chartPointLift j f i hr x, ← Main.affineCoord_ne _ k hk i, not_ne_iff]

end Q484.Local
