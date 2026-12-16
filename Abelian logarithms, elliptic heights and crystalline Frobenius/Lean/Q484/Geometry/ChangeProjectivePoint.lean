import Q484.Geometry.SpecFromPoint
import Q484.Geometry.ChartEval
import Q484.Geometry.RatioEval
import Q484.Geometry.SectionPullValue
import Q484.Geometry.ProjectiveChartMap

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Geometry
open Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {ι K : Type} [Field K] [Algebra K ℂ] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space ι K) [IsClosedImmersion e]

theorem chartRatioValue (i : ι) [Algebra K Γ(Y.left, e ⁻¹ᵁ U K i)]
    (q : poly K i →ₐ[K] Γ(Y.left, e ⁻¹ᵁ U K i))
    (hq : ∀ p, q p = e.app (U K i) (chartEquiv K i p))
    (φ : Γ(Y.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ Y)
    (hx : (specFamily φ).left ≫ ((affine_U K i).preimage e).fromSpec = x.left)
    (hi : x.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i) (k : {k : ι // k ≠ i}) :
    φ (q (X k)) = ratioValue K (x.left ≫ e) (i := i) hi k.val := by
  rw [← chartEval _ ((affine_U K i).preimage e) φ x hx hi, hq, chartEquiv_X]
  exact sectionPullValue x.left e _ _ hi

theorem changeProjectivePoint
    [∀ i, Algebra K Γ(Y.left, e ⁻¹ᵁ U K i)]
    (hbase : ∀ i, ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K i))))
    (q : ∀ i, poly K i →ₐ[K] Γ(Y.left, e ⁻¹ᵁ U K i))
    (hq : ∀ i p, q i p = e.app (U K i) (chartEquiv K i p))
    (i : ι) (φ : Γ(Y.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ)
    (r : ι → ℂ) (hi : r i = 1) (hr : ∀ k, φ (q i (X k)) = r k.val)
    (j : ι) (hj : r j ≠ 0) :
    ∃ ψ : Γ(Y.left, e ⁻¹ᵁ U K j) →ₐ[K] ℂ,
      (∀ k, ψ (q j (X k)) = r k.val / r j) ∧
      (specFamily ψ).left ≫ ((affine_U K j).preimage e).fromSpec =
        (specFamily φ).left ≫ ((affine_U K i).preimage e).fromSpec := by
  let x := specFamily φ ≫ projectiveChartMap Y e i (hbase i)
  have hx : (specFamily φ).left ≫ ((affine_U K i).preimage e).fromSpec = x.left := rfl
  have hxi : x.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i :=
    (((affine_U K i).preimage e).isoSpec.inv ((specFamily φ).left (⊥ : PrimeSpectrum ℂ))).property
  have hri (k : ι) : ratioValue K (x.left ≫ e) (i := i) hxi k = r k := by
    by_cases h : k = i
    · subst k
      exact (ratioValue_diag K _ _).trans hi.symm
    · exact (chartRatioValue Y e i (q i) (hq i) φ x hx hxi ⟨k,h⟩).symm.trans (hr _)
  have hxj : x.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K j := by
    by_cases h : j = i
    · subst j
      exact hxi
    · have hmem := (chartEval_basic _ ((affine_U K i).preimage e) φ x hx
        (q i (X ⟨j,h⟩))).mpr (by rw [hr]; exact hj)
      rw [hq, chartEquiv_X, ← Scheme.preimage_basicOpen, ratio_basicOpen] at hmem
      exact hmem.2
  have hb : ((affine_U K j).preimage e).fromSpec ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K j))) := by
    exact (Category.assoc _ _ _).trans (hbase j)
  obtain ⟨ψ,hψ⟩ := exists_specFamily_of_point Y _ ((affine_U K j).preimage e) hb x hxj
  refine ⟨ψ, fun k => ?_, hψ.trans hx.symm⟩
  rw [chartRatioValue Y e j (q j) (hq j) ψ x hψ hxj, eq_div_iff hj, ← hri j, ← hri k.val]
  exact ratioValue_mul K (x.left ≫ e) (i := i) (j := j) hxi hxj _

end Q484.Geometry


