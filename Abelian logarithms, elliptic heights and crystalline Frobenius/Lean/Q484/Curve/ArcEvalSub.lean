import Q484.Curve.ArcFieldContinuous
import Q484.Curve.ArcSectionPoint

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem arc_eval_sub_tendsto {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {X : Over (Spec (.of F))}
    (U : X.left.Opens) (hU : IsAffineOpen U)
    (v : L → Γ(X.left,U) →ₐ[F] L)
    (ha : ∀ a, AnalyticAt L (fun z => v z a) 0)
    (A : AbelianVariety F) (morph : X ⟶ A.variety) :
    let i : Over.mk (chartBase F Γ(X.left,U)) ⟶ X :=
      Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := X) U hU)
    let y : L → A.trivialExtension.ambientPoints L :=
      fun z => Additive.ofMul (basicChartPoint (v z) ≫ i ≫ morph)
    Tendsto (fun z => y z - y 0) (𝓝 0) (@nhds _ (A.trivialExtension.ambientTopology (L := L)) 0) := by
  intro i
  let w := fun z => basicChartPoint (v z) ≫ i
  have hw (z : L) : (w z).left (⊥ : PrimeSpectrum L) ∈ U := by
    change hU.fromSpec _ ∈ (U : Set X.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  have he (z : L) : ambientEval U (w z) (hw z) = v z := by
    have h : CommRingCat.ofHom (ambientEval U (w z) (hw z)).toRingHom =
        CommRingCat.ofHom (v z).toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono hU.fromSpec).mp
      exact ambientEval_fromSpec U (w z) (hw z) hU
    exact AlgHom.ext fun a => ConcreteCategory.congr_hom h a
  have hev (z : L) (a : Γ(X.left,U)) :
      sectionValue U a (w z).left (hw z) = v z a := DFunLike.congr_fun (he z) a
  have ha' (a : Γ(X.left,U)) :
      AnalyticAt L (fun z => sectionValue U a (w z).left (hw z)) 0 := by
    simp only [hev]
    exact ha a
  simpa only [w,Category.assoc] using arc_field_sub_tendsto U hU w hw ha' A morph

end Q484.Curve

