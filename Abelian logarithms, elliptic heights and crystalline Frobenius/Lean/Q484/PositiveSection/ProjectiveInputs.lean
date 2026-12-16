import Q484.PositiveSection.Canonical
import Q484.Geometry.OriginGrowth
import Q484.Geometry.KernelLift
import Q484.Projection.Conclusion

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem projectiveInputs {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    (externalFW : fanWan84 A emb i q)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hb : SectionBounds K (fun k => q (X k)) p w δ) :

    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∃ (D d : ℕ) (P Q : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q ∧ (∀ v, exp (e (u v)) = E.ambientKernel ℂ v) ∧
    BoundAt K coord p w δ D d P Q ∧
    ∃ hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left,U))),
    section19 g coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)) ∧
    growth19 coord (fun m φ => character e exp m (E.chartLiftPoint hU hbase s hs φ)) := by
  intro U hU coord g
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨C,good⟩ := periodParameters E e
  obtain ⟨u,hu⟩ := hexp.kernelLift onto C good e
  have hbase : hU.isoSpec.inv ≫ U.ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, U))) :=
    (Category.assoc _ _ _).symm.trans (sectionAlgebra_fromSpec (A := A.variety) U hU)
  have hfw := fixed_section_approximation hexp onto C good e ker emb i he hbase q hq s hs
    (A.originChartPoint U hU hbase hi) externalFW
  have hg := affine_section_growth hexp onto C good e ker emb i he hbase q hq s hs
  unfold SectionBounds at hb
  obtain ⟨D,d,P,Q,hb'⟩ := @hb (inferInstance : Algebra K ℂ)
  exact ⟨D,d,P,Q,u,hb'.1,hb'.2.1,hu,
    hb',hbase,hfw,hg⟩

end Q484.PositiveSection

