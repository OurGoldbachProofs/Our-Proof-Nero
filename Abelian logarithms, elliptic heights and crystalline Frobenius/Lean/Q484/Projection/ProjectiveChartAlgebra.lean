import Q484.Projection.ProjectiveChartConstants

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def chartAlgEquiv [Algebra K Γ(space ι K, U K i)]
    (h : (affine_U K i).isoSpec.inv ≫ (U K i).ι ≫ projection ι K =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(space ι K, U K i)))) :
    poly K i ≃ₐ[K] Γ(space ι K, U K i) where
  __ := chartEquiv K i
  commutes' a := by
    change chartEquiv K i (C a) = algebraMap K Γ(space ι K, U K i) a
    have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C) =
        CommRingCat.ofHom (algebraMap K Γ(space ι K, U K i)) :=
      Spec.map_injective ((chart_projection K i).symm.trans h)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

end
end Q484.Projection.ProjectiveChart
