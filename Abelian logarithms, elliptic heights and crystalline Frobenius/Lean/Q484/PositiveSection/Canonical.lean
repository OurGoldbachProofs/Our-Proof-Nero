import Q484.Geometry.ChartUnique
import Q484.Projection.Conclusion
import Q484.Geometry.AffineEval
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {F : Type} [Field F] {A : AbelianVariety F}

attribute [local instance] sectionAlgebra
theorem canonical_coordinates [CharZero F] (E : VectorExtension A) (h : ProjectiveEmbedding A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) F) (i : Fin n),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) F = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U F i ∧
      ∃ (hV : IsAffineOpen (e ⁻¹ᵁ U F i)),
        Algebra.FiniteType F Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        IsDomain Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        hV.isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ A.variety.hom =
          Spec.map (CommRingCat.ofHom (algebraMap F Γ(A.variety.left, e ⁻¹ᵁ U F i))) ∧
        (∃ s : (e ⁻¹ᵁ U F i).toScheme ⟶ E.total.left,
          s ≫ E.projection.left = (e ⁻¹ᵁ U F i).ι) ∧
        ∃ q : poly F i →ₐ[F] Γ(A.variety.left, e ⁻¹ᵁ U F i), Function.Surjective q ∧
          (∀ p, q p = e.app (U F i) (chartEquiv F i p)) ∧
          Coordinates (A := A) (V := e ⁻¹ᵁ U F i) e i q := by
  obtain ⟨n,e,i,hc,he,hi,hV,rest⟩ := fixed_coordinates E h
  have hb :
            hV.isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F Γ(A.variety.left, e ⁻¹ᵁ U F i))) :=
    (Category.assoc _ _ _).symm.trans (sectionAlgebra_fromSpec (A := A.variety) _ hV)
  obtain ⟨alg,hft,hd,hbase,hs,q,hq,heq,co⟩ := rest
  have hsame := chartAlgebra_unique A.variety e i alg
    (sectionAlgebra (A := A.variety) (e ⁻¹ᵁ U F i)) hbase hb
  subst alg
  exact ⟨n,e,i,hc,he,hi,hV,hft,hd,hbase,hs,q,hq,heq,co⟩

end Q484.Projection


