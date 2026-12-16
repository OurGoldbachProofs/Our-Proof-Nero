import Q484.AddChange.Pivot
import Q484.Local.RelativeChartLift
import Q484.Local.RelativeIncidence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj

namespace Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : Over (Spec (.of K))}
    (j : E ⟶ A.variety) [IsClosedImmersion j.left]
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i : I) (cut : HyperplaneCut e i j.left)

include cut

theorem shiftZero_lift (k : I) (y : A.pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k)
    (hz : pivotRatios e k y hy i = 0) :
    ∃ z : Over.mk (fieldSpecMap K F) ⟶ E, z ≫ j = y.toMul := by
  apply (relativeChartLift j e i cut y.toMul).mpr
  intro hi
  unfold pivotRatios at hz
  rw [Q484.AddGraph.chartEval] at hz
  refine (Q484.Main.eval_nonzero (y.toMul.left ≫ e)
    (sectionEquiv K k (ratio K k i)) hy).mpr ?_ hz
  rw [ratio_basicOpen]
  exact ⟨hy, hi⟩

theorem shiftZero_support {κ : Type} [Finite κ] (t : κ → A.pointsOver F)
    (x : A.pointsOver F)
    (h : ∀ b, ∃ (k : I) (hy : (t b + x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k),
      pivotRatios e k (t b + x) hy i = 0) :
    (Pi.lift (fun b => (t b).toMul)).left (⊥ : PrimeSpectrum F) ∈
      closure (Set.range (incidenceMap κ j).left) := by
  refine relativeIncidence_bad_support (fieldSpecMap K F) j (fun b => (t b).toMul)
    ⟨x.toMul, fun b => ?_⟩
  obtain ⟨k,hy,hz⟩ := h b
  exact shiftZero_lift j e i cut k (t b + x) hy hz

end Q484.Projection
