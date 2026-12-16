import Q484.Projection.GGKHeight
import Q484.Projection.GGKFixed

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem silvermanHeight_of_ggk {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (hggk : GGKComparison (K := K) A) :
    SilvermanHeight (K := K) A := by
  obtain ⟨I, finI, e, closedE, he, h, C, hC, hf⟩ := hggk
  intro J _ g _ hg
  obtain ⟨B,D,hB,hD,hcomp⟩ := ggk_height (A := A) e he g hg
  refine ⟨fun F _ _ _ y => D * h F y, D * C + B, add_nonneg (mul_nonneg hD hC) hB, ?_⟩
  intro F _ _ _
  obtain ⟨hn, hbase, habs⟩ := hf F
  obtain ⟨hpos, hquad⟩ := ggk_quadratic (h := h F) hn
  refine ⟨fun y => mul_nonneg hD (hpos y), ?_, ?_, ?_⟩
  · intro n y
    exact (congrArg (D * ·) (hquad n y)).trans (mul_left_comm D ((n : ℝ)^2) (h F y))
  · intro P
    exact congrArg (D * ·) (hbase P)
  · intro y j hj
    have hx : e (y.toMul.left (⊥ : PrimeSpectrum F)) ∈ ⨆ i : I, U K i := by
      rw [Q484.Projection.ProjectiveChart.cover]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have hmax : max 0 (affineHeight (pivotRatios e i y hi)) ≤ h F y + C := by
      exact max_le (add_nonneg (hpos y) hC)
        (by linarith only [(abs_le.mp (habs y i hi)).2])
    apply (hcomp i j F y hi hj).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left hmax hD) (le_refl B)).trans
      (by rw [mul_add, add_assoc])

end Q484.AddChange
