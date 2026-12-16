import Q484.Projection.VeroneseCompatibility
import Q484.Projection.VeroneseFactor

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem diag_coord {ι F : Type} [Field F] {T : Scheme.{0}}
    (i : ι) (g : MvPolynomial ι F) (d : ℕ)
    (f : space ι F ⟶ space (Coord ι) F)
    (hf : (U F i).ι ≫ f = fromChart F i (diag i) (chartMap (X i * g) d i))
    (x : T ⟶ space ι F) (y : T ⟶ space (Coord ι) F) (h : x ≫ f = y)
    (hi : x ⁻¹ᵁ U F i = ⊤) (hj : y ⁻¹ᵁ U F (diag i) = ⊤) :
    coord y (diag i) hj none = homValue x i hi g := by
  obtain ⟨t, ht⟩ := factor_chart x i hi
  subst x
  rw [Category.assoc, hf] at h
  subst y
  rw [chart_coord]
  change homValue _ i hi (X i * g) = _
  unfold homValue
  rw [map_mul, specialize_self, one_mul]

end Q484.Projection.Veronese
