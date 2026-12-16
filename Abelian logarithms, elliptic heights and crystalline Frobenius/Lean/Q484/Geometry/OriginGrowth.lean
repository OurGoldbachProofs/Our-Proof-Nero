import Q484.PositiveSection.Fixed
import Q484.Projection.Embedding
import Q484.Geometry.OriginChartPoint
import Q484.Geometry.PeriodParameters

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry
open Q484.Projection Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch
    Q484.Readout Q484.TangentBase Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem origin_section_estimates (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (projective : ProjectiveEmbedding A) :
    ∃ (r : ℕ) (e : A.variety.left ⟶ space (Fin r) K) (i : Fin r)
      (_ : IsClosedImmersion e) (_ : Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K i))
      (hbase : ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ A.variety.hom =
        Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i))))
      (q : poly K i →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K i))
      (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι),
      e ≫ projection (Fin r) K = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U K i ∧
      Function.Surjective q ∧ (∀ p, q p = e.app (U K i) (chartEquiv K i p)) ∧
      let f := fun (m : Fin n → ℤ) φ => character P exp m
        (E.chartLiftPoint ((affine_U K i).preimage e) hbase s hs φ)
      growth19 (fun k => q (X k)) f ∧
      (fanWan84 A e i q →
        section19 (Module.finrank K (lieSpace A.variety A.origin)) (fun k => q (X k)) f) := by
  obtain ⟨r, e, i, hc, he, hi, hV, alg, _, _, hbase, ⟨s, hs⟩, q, surj, hq⟩ :=
    affine_at_origin E projective
  obtain ⟨C, good⟩ := periodParameters E P
  refine ⟨r, e, i, hc, alg, hbase, q, s, hs, he, hi, surj, hq, ?_, ?_⟩
  · exact affine_section_growth hexp onto C good P ker e i he hbase q hq s hs
  · exact fixed_section_approximation hexp onto C good P ker e i he hbase q hq s hs
      (A.originChartPoint (e ⁻¹ᵁ U K i) hV hbase hi)

end Q484.Geometry

