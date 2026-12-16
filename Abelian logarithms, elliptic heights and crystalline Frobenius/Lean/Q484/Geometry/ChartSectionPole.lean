import Q484.Geometry.PoleAgreement
import Q484.Geometry.ProjectiveChartMap
import Q484.Geometry.SectionPullValue
import Q484.PositiveSection.Maximal

open CategoryTheory AlgebraicGeometry MvPolynomial
open Q484.Projection.ProjectiveChart Q484.PositiveSection
namespace Q484.Geometry.VectorExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space ι K) [IsClosedImmersion e] (i j : ι)
    [Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K j)]
    (hbase : ((affine_U K j).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K j).ι ≫ A.variety.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K j))))
    (q : poly K j →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K j))
    (hq : ∀ p, q p = e.app (U K j) (chartEquiv K j p))
    (s : (e ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (e ⁻¹ᵁ U K i).ι)

include hq in
private theorem chartPole_open :
    (specFamilySource K Γ(A.variety.left, e ⁻¹ᵁ U K j)).left.basicOpen
      (chartEquation q (omitted i j)) ≤
        (projectiveChartMap A.variety e j hbase).left ⁻¹ᵁ (e ⁻¹ᵁ U K i) := by
  have he : Option.elim (omitted i j) j Subtype.val = i := by
    by_cases hij : i = j
    · subst i
      simp [omitted]
    · simp [omitted, hij]
  have h := projectiveChartMap_open A.variety e j hbase q hq (omitted i j)
  rw [he] at h
  exact h

def chartPole :
    poleOpen (T := specFamilySource K Γ(A.variety.left, e ⁻¹ᵁ U K j))
      (chartEquation q (omitted i j)) ⟶ E.total :=
  E.poleSection _ (projectiveChartMap A.variety e j hbase) (e ⁻¹ᵁ U K i)
    (chartPole_open e i j hbase q hq) s hs

theorem chartPole_project :
    E.chartPole e i j hbase q hq s hs ≫ E.projection =
      poleInclusion (T := specFamilySource K Γ(A.variety.left, e ⁻¹ᵁ U K j))
        (chartEquation q (omitted i j)) ≫ projectiveChartMap A.variety e j hbase :=
  E.poleSection_project _ _ _ (chartPole_open e i j hbase q hq) s hs

theorem chartPole_agreement (ψ : Γ(A.variety.left, e ⁻¹ᵁ U K j) →ₐ[K] ℂ)
    (hψ : Option.elim (omitted i j) (1 : ℂ) (fun k => ψ (q (X k))) ≠ 0)
    (y : Spec (.of ℂ) ⟶ (e ⁻¹ᵁ U K i).toScheme)
    (hy : y ≫ (e ⁻¹ᵁ U K i).ι = (specFamily ψ).left ≫ ((affine_U K j).preimage e).fromSpec) :
    (liftedSection (E := E) (T := specFamilySource K Γ(A.variety.left, e ⁻¹ᵁ U K j))
      (chartEquation q (omitted i j)) (E.chartPole e i j hbase q hq s hs)
      (specFamily ψ)).toMul.left = y ≫ s := by
  refine E.poleAgreement (chartEquation q (omitted i j)) (projectiveChartMap A.variety e j hbase)
    (e ⁻¹ᵁ U K i) (chartPole_open e i j hbase q hq) s hs (specFamily ψ) ?_ y hy
  rw [sectionScalar_chartEquation]
  cases h : omitted i j <;> rw [h] at hψ <;> simpa using hψ

end
end Q484.Geometry.VectorExtension
