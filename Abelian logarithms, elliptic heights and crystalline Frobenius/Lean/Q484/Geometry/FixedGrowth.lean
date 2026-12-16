import Q484.Geometry.ChartGrowth
import Q484.Geometry.ChartUnique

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

theorem fixed_chart_growth (hexp : complexExponential E exp)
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
    (S : (Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ) → E.ambientPoints ℂ)
    (hS : ∀ φ, (S φ).toMul.left =
      (specFamily φ).left ≫ ((affine_U K i).preimage e).isoSpec.inv ≫ s) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame (fun k => q (X k)) φ‖ →
        ‖character P exp m (S φ)‖ ≤ Real.exp (B * M * (eta ^ d)⁻¹) := by
  choose alg H using fun j => chartPullback A.variety e he j
  have ha : al = alg i := chartAlgebra_unique A.variety e i al (alg i) hbase (H i).2.1
  subst al
  letI : ∀ j, Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K j) := alg
  choose Q hsurj hQ using fun j => (H j).2.2
  have eq : q = Q i := by
    apply AlgHom.ext
    intro p
    exact (hq p).trans (hQ i p).symm
  subst q
  exact projective_section_growth hexp onto C good P ker e i
    (fun j => (H j).2.1) Q hQ hsurj s hs S hS

end Q484.Geometry


