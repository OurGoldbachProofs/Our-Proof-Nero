import Q484.JointCrystal.CurveBoxTaylorDeriv
import Q484.JointCrystal.CurveBoxTaylorValue
import Q484.Signed.SigmaRatio
import Q484.Signed.SigmaProduct

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Q484.Signed Filter Topology
set_option maxHeartbeats 2100000

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {P : PowerSeries K} {z q : K} {A B : ℝ}

omit [CompleteSpace K] in
theorem curveBoxTaylorDerivativeBound (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n) (n : ℕ) :
    ‖coeff n (derivative P)‖ ≤ (A*B)*B^n := by
  rw [coeff_derivative,norm_mul,← Nat.cast_add_one]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one K (n+1))).trans ((hP _).trans_eq ?_)
  rw [pow_succ',mul_assoc]

omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem curveBoxSigmaSub {R : PowerSeries K} {a b : K}
    (hp : SeriesValue q P a) (hr : SeriesValue q R b) :
    SeriesValue q (P-R) (a-b) := by
  constructor
  · simpa only [map_sub,sub_mul] using hp.1.sub hr.1
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hp.2.add hr.2)
    rw [map_sub,sub_mul]
    exact norm_sub_le _ _

theorem curveBoxSigmaTaylor (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n) (hB : 0 ≤ B)
    (hz : B*‖z‖ < 1) (hq : B*‖q‖ < 1) :
    SeriesValue q (sigmaCurv (curveBoxTaylorSeries P z)) (hValue (sigmaCurv P) (z+q)) := by
  have hsum : B * ‖z+q‖ < 1 := by
    refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max z q) hB).trans_lt ?_
    rw [mul_max_of_nonneg _ _ hB]
    exact max_lt hz hq
  have both {R : PowerSeries K} {C : ℝ} (h : ∀ n, ‖coeff n R‖ ≤ C*B^n) :
      SeriesValue (z+q) R (hValue R (z+q)) ∧
      SeriesValue q (curveBoxTaylorSeries R z) (hValue R (z+q)) := by
    have hs := hValue_summable h hB hsum
    have ht := hValue_summable (curveBoxTaylorSeries_bound h hB hz) hB hq
    refine ⟨⟨hs.of_norm.hasSum,hs⟩,?_⟩
    rw [← curveBoxTaylorValue h hB hz hq]
    exact ⟨ht.of_norm.hasSum,ht⟩
  obtain ⟨a,b⟩ := both hP
  obtain ⟨a₁,b₁⟩ := both (curveBoxTaylorDerivativeBound hP)
  obtain ⟨a₂,b₂⟩ := both (curveBoxTaylorDerivativeBound (curveBoxTaylorDerivativeBound hP))
  have he := curveBoxSigmaSub (a₂.mul a) (a₁.pow 2)
  unfold sigmaCurv
  rw [curveBoxTaylorSeries_derivative,curveBoxTaylorSeries_derivative,show
    hValue (derivative (derivative P) * P - (derivative P)^2) (z+q) = _ from he.1.tsum_eq]
  exact curveBoxSigmaSub (b₂.mul b) (b₁.pow 2)

theorem curveBoxSigmaTaylor_eventually (hP : ∀ n, ‖coeff n P‖ ≤ A*B^n) (hB : 0 ≤ B)
    (hz : B*‖z‖ < 1) :
    ∀ᶠ q in 𝓝 (0 : K), SeriesValue q (sigmaCurv (curveBoxTaylorSeries P z))
      (hValue (sigmaCurv P) (z+q)) := by
  have hs : ∀ᶠ q : K in 𝓝 0, B*‖q‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  exact hs.mono fun _ h => curveBoxSigmaTaylor hP hB hz h

end Q484.JointCrystal

