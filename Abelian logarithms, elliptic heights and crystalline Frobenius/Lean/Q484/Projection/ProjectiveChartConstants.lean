import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem chart_projection :
    (affine_U K i).isoSpec.inv ≫ (U K i).ι ≫ projection ι K =
      Spec.map (CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C)) := by
  let S := Proj.basicOpenIsoSpec (grading ι K) (X i) (degree_X K i) (by decide)
  have hs : Spec.map (Proj.awayToSection (grading ι K) (X i)) =
      (affine_U K i).isoSpec.inv ≫ S.hom := by
    change _ = (affine_U K i).isoSpec.inv ≫ (affine_U K i).isoSpec.hom ≫
      Spec.map (Proj.awayToSection (grading ι K) (X i))
    rw [Iso.inv_hom_id_assoc]
  have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C) =
      CommRingCat.ofHom (constants ι K) ≫
        CommRingCat.ofHom (fromZeroRingHom (grading ι K) (.powers (X i))) ≫
          Proj.awayToSection (grading ι K) (X i) := by
    exact CommRingCat.hom_ext (RingHom.ext (fun a => chartEquiv_C K i a))
  have ht : S.inv ≫ (U K i).ι ≫ Proj.toSpecZero (grading ι K) =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading ι K) (.powers (X i)))) := by
    rw [← Category.assoc]
    exact Proj.awayι_toSpecZero (grading ι K) (X i) (degree_X K i) (by decide)
  rw [he, Spec.map_comp, Spec.map_comp, hs, ← ht]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, projection]

end
end Q484.Projection.ProjectiveChart
