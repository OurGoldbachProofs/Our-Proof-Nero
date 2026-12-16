import Q484.Projection.VeroneseTransition
import Q484.Projection.VeroneseForms

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {ι F : Type} [Field F] {T : Scheme.{0}}

theorem compare (p : MvPolynomial ι F) (d : ℕ) (hp : p.IsHomogeneous (d+1))
    (i j : ι) (x y : T ⟶ space ι F) (hxy : x = y)
    (hi : x ⁻¹ᵁ U F i = ⊤) (hj : y ⁻¹ᵁ U F j = ⊤)
    (u : T ⟶ space (Coord ι) F) (hu : u ⁻¹ᵁ U F (diag i) = ⊤)
    (hv : u ⁻¹ᵁ U F (diag j) = ⊤)
    (hc : ∀ k, coord u (diag i) hu k = homValue x i hi (forms p d k))
    (k : Coord ι) :
    coord u (diag j) hv k = homValue y j hj (forms p d k) := by
  subst y
  have hunit : IsUnit (coord u (diag i) hu (diag j)) := by
    have h := coord_transition u (diag i) (diag j) hu hv (diag i)
    rw [coord_self] at h
    exact ⟨⟨_, _, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hdiag : homValue x j hj (forms p d (diag j)) = 1 := by
    unfold homValue
    rw [specialize_diag, map_one, map_one]
  apply hunit.mul_left_cancel
  rw [coord_transition, hc, hc, homValue_transition x i j hi hj (forms_homogeneous p d hp k),
    homValue_transition x i j hi hj (forms_homogeneous p d hp (diag j)), hdiag, mul_one]

end Q484.Projection.Veronese
