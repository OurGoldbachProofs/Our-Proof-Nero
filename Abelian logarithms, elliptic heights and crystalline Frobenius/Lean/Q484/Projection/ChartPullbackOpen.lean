import Q484.Projection.ChartPullback
import Q484.Projection.Divisor
import Q484.Projection.Homogenize

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι F : Type} [Field F] (X : Over (Spec (.of F)))
    (e : X.left ⟶ space ι F) [IsClosedImmersion e] (i : ι)

theorem basicOpen_pullback (δ : Γ(X.left, e ⁻¹ᵁ U F i)) :
    ∃ (d : ℕ) (g : MvPolynomial ι F), 0 < d ∧ g.IsHomogeneous d ∧
      e ⁻¹ᵁ Proj.basicOpen (grading ι F) g = X.left.basicOpen δ := by
  obtain ⟨s, hs⟩ := e.app_surjective (U F i) (affine_U F i) δ
  obtain ⟨p, hp⟩ := (chartEquiv F i).surjective s
  obtain ⟨g, hg, hgp⟩ := exists_homogeneous_specialize i p le_rfl
  refine ⟨1 + p.totalDegree, MvPolynomial.X i * g, by omega,
    (isHomogeneous_X F i).mul hg, ?_⟩
  rw [basicOpen_specialize F i g hg, hgp, hp, Scheme.preimage_basicOpen, hs]

end Q484.Projection.ProjectiveChart
