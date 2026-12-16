import Q484.Local.ChartPointLift
import Q484.Local.ChartCartier

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
variable {I K L : Type} [Field K] {E A : Over (Spec (.of K))}
  (j : E ⟶ A) [IsClosedImmersion j.left]
  (f : A.left ⟶ space I K) [IsClosedImmersion f] (i : I)
  (cut : HyperplaneCut f i j.left)

include cut in
theorem relativeChartLift [Field L] {s : Spec (.of L) ⟶ Spec (.of K)}
    (x : Over.mk s ⟶ A) :
    (∃ y : Over.mk s ⟶ E, y ≫ j = x) ↔
      (x.left ≫ f) (⊥ : PrimeSpectrum L) ∉ U K i := by
  rw [← closedPointLiftAux j x, hyperplane_range f i j.left cut]
  rfl

include cut in
theorem relativeChartLift_iff [NormedField L] {s : Spec (.of L) ⟶ Spec (.of K)}
    (x : Over.mk s ⟶ A) :
    (∃ y : Over.mk s ⟶ E, y ≫ j = x) ↔ ¬ Main.inChart (x.left ≫ f) i :=
  relativeChartLift j f i cut x

include cut in
theorem relativeChartLift_zero [NormedField L] {s : Spec (.of L) ⟶ Spec (.of K)}
    (x : Over.mk s ⟶ A) {z : I → L} (hz : Main.Normalized (x.left ≫ f) z) :
    (∃ y : Over.mk s ⟶ E, y ≫ j = x) ↔ z i = 0 := by
  rw [relativeChartLift_iff j f i cut x, ← hz.mem i, not_ne_iff]

include cut in
theorem relativeChartLift_affine [NormedField L] {s : Spec (.of L) ⟶ Spec (.of K)}
    (x : Over.mk s ⟶ A) (k : I) (hk : Main.inChart (x.left ≫ f) k) :
    (∃ y : Over.mk s ⟶ E, y ≫ j = x) ↔ Main.affineCoord (x.left ≫ f) k hk i = 0 := by
  rw [relativeChartLift_iff j f i cut x, ← Main.affineCoord_ne _ k hk i, not_ne_iff]

include cut in
theorem relativeChartLiftBase (x : fieldSource K ⟶ A) :
    (∃ y : fieldSource K ⟶ E, y ≫ j = x) ↔ pointSupport A x ∉ f ⁻¹ᵁ U K i :=
  relativeChartLift j f i cut x

end Q484.Local
