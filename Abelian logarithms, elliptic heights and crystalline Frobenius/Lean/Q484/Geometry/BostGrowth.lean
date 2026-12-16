import Q484.Geometry.OriginGrowth
import Q484.Main.ChartPeriods
import Q484.Readout.PeriodTensor
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry
open Q484.Projection Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch
    Q484.Readout Q484.TangentBase Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}

theorem bost_origin_estimates (periods : Q484.Main.bostPeriods E)
    (projective : ProjectiveEmbedding A) :
    ∃ (n : ℕ) (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
        fieldRows E.total ℂ)
      (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)),
      Function.Surjective exp ∧ complexExponential E exp ∧
      (∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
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
  obtain ⟨exp, onto, hexp, free, fin, comparison, inc⟩ := periods
  obtain ⟨P, ker⟩ := period_basis_tensor exp (Module.finBasis ℤ exp.ker) comparison inc
  exact ⟨_, exp, P, onto, hexp, ker, origin_section_estimates hexp onto P ker projective⟩

end Q484.Geometry
