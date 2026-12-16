import Q484.AddChange.BaseChange
import Q484.AddSection.MaxChart
import Q484.AddGraph.ChartEval

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph Q484.AddSection
open Q484.Projection.ProjectiveChart
namespace Q484.AddChange
noncomputable section
set_option maxHeartbeats 950000

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) (i : I)
    (y : A.pointsOver F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)

def pivotRatios (j : I) : F :=
  ambientEval (e ⁻¹ᵁ U K i) y.toMul hy (e.app (U K i) (sectionEquiv K i (ratio K i j)))

theorem pivot {L : Type} [NormedField L] [Algebra K L] (σ : F →ₐ[K] L)
    (c : MaxChart e (Additive.ofMul (changeArrow σ ≫ y.toMul)))
    (r : ℝ) (_hr : 1 ≤ r) (h : ∀ j, ‖σ (pivotRatios e i y hy j)‖ ≤ r) :
    1 ≤ r * ‖c.coord i‖ := by
  have hm := (change_mem σ (e ⁻¹ᵁ U K i) y.toMul).mpr hy
  have hv := h c.idx
  unfold pivotRatios at hv
  rw [change_eval σ _ y.toMul hy hm, chartEval e i _ hm] at hv
  have he := c.normed.chart i hm c.idx
  rw [c.unit] at he
  have hn := congrArg (fun t : L => ‖t‖) he
  simp only [norm_one, norm_mul] at hn
  rw [hn, mul_comm r]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

end
end Q484.AddChange
