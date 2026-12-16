import Q484.Projection.ChartPullback

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Geometry

variable {ι K : Type} [Field K]

/-- The structural morphism determines the scalar action on a projective chart. -/
theorem chartAlgebra_unique (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space ι K) [IsClosedImmersion e] (i : ι)
    (al₁ al₂ : Algebra K Γ(Y.left, e ⁻¹ᵁ U K i))
    (hbase₁ : letI := al₁
      ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K i))))
    (hbase₂ : letI := al₂
      ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K i)))) :
    al₁ = al₂ := by
  have h := Spec.map_injective (hbase₁.symm.trans hbase₂)
  apply Algebra.algebra_ext
  intro k
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) k

end Q484.Geometry
