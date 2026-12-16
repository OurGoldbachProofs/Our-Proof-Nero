import Q484.Crystal.TraceSlopeBallError
import Q484.Crystal.TraceSlopeBallLine
import Q484.Crystal.TraceSlopeBallAffine
import Q484.Crystal.TraceSlopeBallTangent

namespace Q484.Crystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 3200000

theorem trace_slope_ball_step {K : Type*} [NormedField K] [IsUltrametricDist K]
    [DecidableEq K] [CharZero K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (x y u v : K) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hy : y ≠ 0) (hv : v ≠ 0) (same : x = u → y = v)
    (hz : ‖x/y‖ ≤ r) (hz' : ‖u/v‖ ≤ r) (hw : ‖1/y‖ ≤ r^3) (hw' : ‖1/v‖ ≤ r^3)
    (eqx : y^2 = x^3+W.a₄*x+W.a₆) (equ : v^2 = u^3+W.a₄*u+W.a₆)
    (px : 1/y = (x/y)^3 + W.a₄*(x/y)*(1/y)^2 + W.a₆*(1/y)^3)
    (pu : 1/v = (u/v)^3 + W.a₄*(u/v)*(1/v)^2 + W.a₆*(1/v)^3) :
    let s := W.slope x u y v
    let t := W.addX x u s
    let w := W.addY x u y s
    w ≠ 0 ∧ ‖1/w‖ ≤ r^3 ∧ ‖t/w-x/y-u/v‖ ≤ r^5 := by
  let l := traceSlopeBallLine W.a₄ W.a₆ (x/y) (u/v) (1/y) (1/v)
  let c := 1/y-l*(x/y)
  obtain ⟨den,hl,line,hc⟩ := trace_slope_ball_line W.a₄ W.a₆ (x/y) (u/v) (1/y) (1/v)
    r ha hb hr hr1 hz hz' hw hw' px pu
  have p : c*y = 1-l*x := trace_ball_incidence x y l c hy rfl
  have q : c*v = 1-l*u := trace_ball_incidence u v l c hv line.symm
  have tangent : x = u → c*(3*x^2+W.a₄) = -2*l*y ∧ c ≠ 0 ∧
      c*((3*x^2+W.a₄)/(2*y)) = -l := by
    intro he
    have e : l * traceSlopeBallDen W.a₄ W.a₆ (u/v) (1/y) (1/v) =
        (x/y)^2+(x/y)*(u/v)+(u/v)^2+W.a₄*(1/y)^2 :=
      div_mul_cancel₀ _ (norm_ne_zero_iff.mp (den.trans_ne one_ne_zero))
    rw [← he,← same he] at e
    exact trace_slope_ball_tangent W.a₄ W.a₆ x y l c hy (by norm_num) eqx e p
  obtain ⟨_,sum,image⟩ := trace_slope_ball_affine W x y u v l c h₁ h₂ h₃ p q
    (fun he => ⟨same he,(tangent he).2.2,mul_ne_zero (by norm_num) hy⟩)
  exact trace_slope_ball_error W.a₄ W.a₆ x y u v _ _ l c r ha hb hr hr1 hl hc hz hz'
    hy hv eqx equ p q (fun he => ⟨(tangent he).1,(tangent he).2.1⟩) sum image

end Q484.Crystal
