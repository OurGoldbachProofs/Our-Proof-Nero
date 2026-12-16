import Q484.Projection.TorsorLocalized
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem section_scalar_pull {K : Type} [Field K] {X Y : Over (Spec (.of K))}
    (f : X ⟶ Y) {U V : Y.left.Opens} (h : U ≤ V) (a : K) :
    algebraMap K Γ(X.left, f.left ⁻¹ᵁ U) a =
      f.left.app U (Y.left.presheaf.map (homOfLE h).op (algebraMap K Γ(Y.left, V) a)) := by
  have he : Y.hom.appLE ⊤ V (by simp) ≫ Y.left.presheaf.map (homOfLE h).op ≫
      f.left.app U = X.hom.appLE ⊤ (f.left ⁻¹ᵁ U) (by simp) := by
    rw [← Category.assoc, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE, Over.w f]
  exact (ConcreteCategory.congr_hom he ((Scheme.ΓSpecIso (.of K)).inv a)).symm

theorem total_scalar {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (V : A.variety.left.Opens) (δ : Γ(A.variety.left, V)) (a : K) :
    algebraMap K Γ(E.total.left, E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) a =
      E.projection.left.app (A.variety.left.basicOpen δ)
        (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op
          (algebraMap K Γ(A.variety.left, V) a)) :=
  section_scalar_pull E.projection (A.variety.left.basicOpen_le δ) a

end Q484.Projection
