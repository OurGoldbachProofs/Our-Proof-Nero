import Q484.Tubes.AmbientLabel
import Q484.Main.ProjectiveCoordinates

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Tubes
open Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {Idx : Type}

def projectPoint (E : VectorExtension A) (e : A.variety.left ⟶ space Idx K)
    (p : fieldRows E.total ℂ) : Spec (.of ℂ) ⟶ space Idx K :=
  p.toMul.left ≫ E.projection.left ≫ e

theorem projective_pull (E : VectorExtension A) (e : A.variety.left ⟶ space Idx K)
    (j : Idx) :
    ∃ (U : (ambientBase E.total ℂ).left.Opens) (z : Idx → Γ((ambientBase E.total ℂ).left,U)),
      (∀ p : fieldRows E.total ℂ, pointSupport _ (ambientBasePoint p.toMul) ∈ U ↔
        Main.inChart (projectPoint E e p) j) ∧
      ∀ (p : fieldRows E.total ℂ) (hp : pointSupport _ (ambientBasePoint p.toMul) ∈ U)
        (hj : Main.inChart (projectPoint E e p) j) (i : Idx),
        sectionValue U (z i) (ambientBasePoint p.toMul).left hp =
          Main.affineCoord (projectPoint E e p) j hj i := by
  let f : (ambientBase E.total ℂ).left ⟶ space Idx K :=
    pullback.fst E.total.hom (fieldSpecMap K ℂ) ≫ E.projection.left ≫ e
  have h (p : fieldRows E.total ℂ) :
      (ambientBasePoint p.toMul).left ≫ f = projectPoint E e p := by
    unfold f projectPoint
    rw [← Category.assoc, ambientBasePoint_fst]
  refine ⟨f ⁻¹ᵁ U K j, fun i ↦ f.app (U K j) (sectionEquiv K j (ratio K j i)), ?_, ?_⟩
  · intro p
    change Main.inChart ((ambientBasePoint p.toMul).left ≫ f) j ↔ _
    rw [h p]
  intro p hp hj i
  have aux (y : Spec (.of ℂ) ⟶ space Idx K) (he : y = projectPoint E e p)
      (hy : Main.inChart y j) : Main.affineCoord y j hy i =
        Main.affineCoord (projectPoint E e p) j hj i := by
    subst y
    rfl
  exact aux _ (h p) hp

end
end Q484.Tubes


