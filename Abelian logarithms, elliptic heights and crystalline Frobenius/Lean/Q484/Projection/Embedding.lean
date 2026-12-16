import Q484.Projection.Atlas
import Q484.Projection.ChartPullback
import Q484.Projection.TorsorSection
import Q484.Projection.Homogenize
import Q484.Projection.Bounds

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F]

/-- Milne, Abelian Varieties, Theorem 7.1 (projectivity over the ground field). -/
def ProjectiveEmbedding (A : AbelianVariety F) : Prop :=
  ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) F), IsClosedImmersion e ∧
    e ≫ projection (Fin n) F = A.variety.hom

theorem affine_at_origin {A : AbelianVariety F} (E : VectorExtension A)
    (h : ProjectiveEmbedding A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) F) (i : Fin n),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) F = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U F i ∧
      ∃ (hV : IsAffineOpen (e ⁻¹ᵁ U F i)) (_ : Algebra F Γ(A.variety.left, e ⁻¹ᵁ U F i)),
        Algebra.FiniteType F Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        IsDomain Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        hV.isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ A.variety.hom =
          Spec.map (CommRingCat.ofHom (algebraMap F Γ(A.variety.left, e ⁻¹ᵁ U F i))) ∧
        (∃ s : (e ⁻¹ᵁ U F i).toScheme ⟶ E.total.left,
          s ≫ E.projection.left = (e ⁻¹ᵁ U F i).ι) ∧
        ∃ q : poly F i →ₐ[F] Γ(A.variety.left, e ⁻¹ᵁ U F i), Function.Surjective q ∧
          ∀ p, q p = e.app (U F i) (chartEquiv F i p) := by
  obtain ⟨n, e, hc, he⟩ := h
  obtain ⟨i, hi, hV, hd⟩ := origin_chart A e
  obtain ⟨alg, hft, hbase, q, hq, hq'⟩ := chartPullback A.variety e he i
  have : IsAffine (e ⁻¹ᵁ U F i).toScheme := hV
  exact ⟨n, e, i, hc, he, hi, hV, alg, hft, hd, hbase,
    affineSection E (e ⁻¹ᵁ U F i).ι, q, hq, hq'⟩

end Q484.Projection
