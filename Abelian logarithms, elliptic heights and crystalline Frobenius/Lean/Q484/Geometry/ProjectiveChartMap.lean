import Q484.Geometry.ProjectivePole
import Q484.Geometry.PoleFactor
import Q484.PositiveSection.Bounded

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.PositiveSection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {ι K : Type} [Field K] (Y : Over (Spec (.of K)))
    (e : Y.left ⟶ space ι K) [IsClosedImmersion e] (i : ι)
    [Algebra K Γ(Y.left, e ⁻¹ᵁ U K i)]
    (hbase : ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, e ⁻¹ᵁ U K i))))

def projectiveChartMap : specFamilySource K Γ(Y.left, e ⁻¹ᵁ U K i) ⟶ Y :=
  Over.homMk ((affine_U K i).preimage e).fromSpec (by
    change (((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι) ≫ Y.hom = _
    rw [Category.assoc]
    exact hbase)

theorem projectiveChartMap_left :
    (projectiveChartMap Y e i hbase).left = ((affine_U K i).preimage e).fromSpec := rfl

theorem projectiveChartMap_open
    (q : poly K i →ₐ[K] Γ(Y.left, e ⁻¹ᵁ U K i))
    (hq : ∀ p, q p = e.app (U K i) (chartEquiv K i p))
    (j : Option {k : ι // k ≠ i}) :
    (specFamilySource K Γ(Y.left, e ⁻¹ᵁ U K i)).left.basicOpen (chartEquation q j) ≤
      (projectiveChartMap Y e i hbase).left ⁻¹ᵁ
        (e ⁻¹ᵁ U K (Option.elim j i Subtype.val)) := by
  cases j with
  | some j => exact projective_ratio_open Y e i q hq j
  | none =>
    intro x _
    exact (((affine_U K i).preimage e).isoSpec.inv x).property

end
end Q484.Geometry
