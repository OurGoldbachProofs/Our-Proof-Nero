import Q484.JointCrystal.CurveBoxMarkedUnit
import Q484.JointCrystal.CurveBoxUnitLogProduct

namespace Q484.JointCrystal
open NormedSpace

set_option maxHeartbeats 1600000

theorem curveBoxMarkedLog {K : Type} [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (di dj ds σi σj σs s tq y H : K)
    (hi : di ≠ 0) (hj : dj ≠ 0) (hsum : ds ≠ 0) (hs : s ≠ 0)
    (ni : ‖di‖ = ‖σi‖) (nj : ‖dj‖ = ‖σj‖) (nsum : ‖ds‖ = ‖σs‖)
    (hy : y = s * ds / (di * dj)) (hH : H = s * σs / (σi * σj) * exp (-tq))
    (hg : ‖tq‖ₑ < (expSeries K K).radius)
    (ha : IsIntegral ℚ_[p] (ds * σi * σj / (di * dj * σs)))
    (he : IsIntegral ℚ_[p] (exp tq)) :
    ∃ (hA : IsIntegral ℚ_[p] (y/H)) (hU : ‖y/H‖ = 1)
      (hr : ‖ds * σi * σj / (di * dj * σs)‖ = 1),
      curveBoxUnitLog p (y/H) hA hU =
        curveBoxUnitLog p (ds * σi * σj / (di * dj * σs)) ha hr + tq := by
  have ht : tq ∈ Metric.eball (0 : K) (expSeries K K).radius := by
    simpa only [Metric.mem_eball, edist_zero_right] using hg
  have hn : -tq ∈ Metric.eball (0 : K) (expSeries K K).radius := by
    simpa only [Metric.mem_eball, edist_zero_right, enorm_neg] using hg
  have hexp : exp tq * exp (-tq) = 1 := by
    rw [← exp_add_of_mem_ball ht hn,add_neg_cancel,exp_zero]
  obtain ⟨eq,hr⟩ := curveBoxMarkedUnit di dj ds σi σj σs s tq y H
    hi hj hsum hs ni nj nsum hy hH hexp
  rw [eq]
  exact ⟨ha.mul he,by rw [norm_mul,hr,curveBoxExpNorm p hg,one_mul],hr,
    curveBoxUnitLogProduct p ha hr hg he⟩

end Q484.JointCrystal

