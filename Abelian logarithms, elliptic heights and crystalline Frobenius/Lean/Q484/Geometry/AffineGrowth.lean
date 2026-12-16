import Q484.Geometry.FixedGrowth
import Q484.Geometry.ChartLiftPoint

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.PositiveSection Q484.Arch Q484.Readout
    Q484.TangentBase Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}

theorem affine_section_growth (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (P : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (P z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    (he : e ≫ projection J K = A.variety.hom)
    [al : Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K i)]
    (hbase : ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i))))
    (q : poly K i →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K i))
    (hq : ∀ p, q p = e.app (U K i) (chartEquiv K i p))
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι)
    :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame (fun k => q (X k)) φ‖ →
        ‖character P exp m (E.chartLiftPoint ((affine_U K i).preimage e) hbase s hs φ)‖ ≤
          Real.exp (B * M * (eta ^ d)⁻¹) :=
  fixed_chart_growth hexp onto C good P ker e i he hbase q hq s hs
    (E.chartLiftPoint ((affine_U K i).preimage e) hbase s hs)
    (E.chartLiftPoint_left ((affine_U K i).preimage e) hbase s hs)

end Q484.Geometry
