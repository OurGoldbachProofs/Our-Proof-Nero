import Q484.JointCrystal.CurveChartRefine
import Q484.Geometry.TorsorLocal
open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Local Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f : B)

instance curveChartRefine_open : IsOpenImmersion (curveChartRefine K f).left := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f))))
  infer_instance

variable (U : (Spec (.of B)).Opens) (hU : PrimeSpectrum.basicOpen f ≤ U)

include hU in
theorem curveChartRefine_factor :
    ∃ j : Over.mk (chartBase K (Localization.Away f)) ⟶ openSource (Over.mk (chartBase K B)) U,
      j ≫ openArrow (Over.mk (chartBase K B)) U = curveChartRefine K f := by
  have hr : Set.range (curveChartRefine K f).left ⊆ Set.range U.ι := by
    rw [U.range_ι, curveChartRefine_range]
    exact hU
  let z := IsOpenImmersion.lift U.ι (curveChartRefine K f).left hr
  have hz : z ≫ U.ι = (curveChartRefine K f).left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk z ?_,?_⟩
  · change z ≫ U.ι ≫ chartBase K B = _
    rw [← Category.assoc,hz]
    exact Over.w (curveChartRefine K f)
  · apply Over.OverMorphism.ext
    exact hz

include hU in
theorem curveChartRefine_section {A G : Over (Spec (.of K))}
    (base : Over.mk (chartBase K B) ⟶ A) (p : G ⟶ A)
    (s : openSource (Over.mk (chartBase K B)) U ⟶ G)
    (hs : s ≫ p = openArrow (Over.mk (chartBase K B)) U ≫ base) :
    ∃ t : Over.mk (chartBase K (Localization.Away f)) ⟶ G,
      t ≫ p = curveChartRefine K f ≫ base := by
  obtain ⟨j,hj⟩ := curveChartRefine_factor (K := K) f U hU
  refine ⟨j ≫ s,?_⟩
  rw [Category.assoc,hs,← Category.assoc,hj]

end Q484.JointCrystal
