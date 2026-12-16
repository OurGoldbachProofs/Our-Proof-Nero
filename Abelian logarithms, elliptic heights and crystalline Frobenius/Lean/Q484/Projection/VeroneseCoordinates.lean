import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.ProjectiveChartConstants

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {ι F : Type} [Field F] {T : Scheme.{0}} (u : T ⟶ space ι F)
  (i : ι) (hi : u ⁻¹ᵁ U F i = ⊤)

def pull : Γ(space ι F, U F i) →+* Γ(T, ⊤) :=
  (u.appLE (U F i) ⊤ (by rw [hi])).hom

def coord (k : ι) : Γ(T, ⊤) :=
  pull u i hi (sectionEquiv F i (ratio F i k))

def homValue (p : MvPolynomial ι F) : Γ(T, ⊤) :=
  pull u i hi (chartEquiv F i (specialize F i p))

theorem coord_self : coord u i hi i = 1 := by
  unfold coord
  rw [ratio_diag, map_one, map_one]

theorem homValue_X (k : ι) : homValue u i hi (X k) = coord u i hi k := by
  by_cases h : k = i
  · subst k
    unfold homValue
    rw [specialize_self, map_one, map_one, coord_self]
  · unfold homValue coord
    rw [specialize, eval₂Hom_X', dite_eq_right h, chartEquiv_X]

end
end Q484.Projection.Veronese
