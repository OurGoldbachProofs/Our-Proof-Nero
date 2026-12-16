import Q484.Local.ChartCartier
import Q484.Local.ChartPointLift

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {I K : Type} [Field K] {A E : Over (Spec (.of K))}
    (j : E ⟶ A) [IsClosedImmersion j.left] (f : A.left ⟶ space I K)
    [IsClosedImmersion f] (c : I) (cut : HyperplaneCut f c j.left)

include cut in
theorem chartCut_zero {L : Type} [NormedField L] [Algebra K L]
    (x : Over.mk (fieldSpecMap K L) ⟶ A) {z : I → L}
    (hz : Main.Normalized (x.left ≫ f) z) :
    (∃ y : Over.mk (fieldSpecMap K L) ⟶ E, y ≫ j = x) ↔ z c = 0 :=
  chartPointLift_zero j f c (hyperplane_range f c j.left cut) x hz

include cut in
theorem chartCut_base (x : fieldSource K ⟶ A) :
    (∃ y : fieldSource K ⟶ E, y ≫ j = x) ↔ pointSupport A x ∉ f ⁻¹ᵁ U K c := by
  rw [← closedPointLiftBase j x, hyperplane_range f c j.left cut]
  rfl

include cut in
theorem chartLoci_cover [GrpObj A] [IsCommMonObj A]
    {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (label : Fac → Tor → (fieldSource K ⟶ A)) (g : ℕ)
    (S : Finset Lab) (h : S.card = g+1) (a : Fac) (t : ↥S → Tor)
    (hbad : ∃ x : fieldSource K ⟶ A, ∀ i,
      pointSupport A (label a (t i) * x) ∉ f ⁻¹ᵁ U K c) :
    t ∈ schemeLoci j label g S a := by
  obtain ⟨x,hx⟩ := hbad
  exact schemeLoci_cover j label g S h a t ⟨x,fun i => (chartCut_base j f c cut _).mpr (hx i)⟩

end Q484.Local
