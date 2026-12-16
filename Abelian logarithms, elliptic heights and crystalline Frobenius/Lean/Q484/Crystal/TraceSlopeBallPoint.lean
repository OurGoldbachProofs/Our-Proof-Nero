import Q484.Crystal.TraceSlopeBallStep
import Q484.Crystal.TraceSlopeBallShort
import Q484.Crystal.TraceSlopeBallSum
import Q484.Crystal.TraceSlopeBallX
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.Crystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 2500000

theorem trace_slope_ball_point {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (P : W.Point) (hp : P ≠ 0) (N : ℕ) (hN : N • P = 0)
    (hn : (N : K) ≠ 0) (hu : ‖(N : K)‖ ≤ 1) :
    ‖affineCoords W P false‖ ≤ 1 / ‖(N : K)‖^2 := by
  let x := fun Q => affineCoords W Q false
  let y := fun Q => affineCoords W Q true
  have eqn := trace_slope_ball_short W h₁ h₂ h₃
  apply trace_slope_ball_x W.a₄ W.a₆ x y ha hb rfl eqn P hp N hN hn hu
  intro big Q good hz
  obtain ⟨hy,hr,hr1,_,hw,px⟩ :=
    trace_slope_ball_coords W.a₄ W.a₆ (x P) (y P) ha hb (eqn P hp) big
  have hx0 : x 0 = 0 := rfl
  by_cases hq : Q = 0
  · subst Q
    rw [add_zero]
    exact ⟨Or.inr ⟨hy,hw.le⟩,by rw [hx0,zero_div,sub_self,sub_zero,norm_zero]; positivity⟩
  by_cases he : P = -Q
  · have hz0 : x P/y P + x Q/y Q = 0 := trace_slope_ball_z_neg W h₁ h₃ P Q he
    have e : P + Q = 0 := by rw [he,neg_add_cancel]
    rw [e]
    refine ⟨Or.inl rfl,?_⟩
    rw [hx0,zero_div,show (0 : K) - x P/y P - x Q/y Q = -(x P/y P + x Q/y Q) by ring,hz0,neg_zero,norm_zero]
    positivity
  obtain ⟨hv,hw'⟩ := good.resolve_left hq
  have same : x P = x Q → y P = y Q := by
    intro h
    rcases (trace_slope_coordinate_iff W P Q hp hq).mp h with e | e
    · rw [e]
    · exact (he (by rw [e,neg_neg])).elim
  obtain ⟨ne,bound,err⟩ := trace_slope_ball_step W h₁ h₂ h₃ ha hb
    (x P) (y P) (x Q) (y Q) ‖x P/y P‖ hr hr1 hy hv same le_rfl hz hw.le hw'
    (eqn P hp) (eqn Q hq) px (trace_slope_ball_short_chart W h₁ h₂ h₃ Q hq hv)
  obtain ⟨sumx,sumy⟩ := trace_slope_ball_sum W P Q hp hq he
  refine ⟨Or.inr ?_,?_⟩
  · unfold y
    rw [sumy]
    exact ⟨ne,bound⟩
  · unfold x y
    rw [sumx,sumy]
    exact err

end Q484.Crystal


