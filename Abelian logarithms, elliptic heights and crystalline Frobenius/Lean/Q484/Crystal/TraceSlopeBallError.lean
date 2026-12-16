import Q484.Crystal.TraceSlopeBallTransfer
import Q484.Crystal.TraceSlopeBallVieta

namespace Q484.Crystal
set_option maxHeartbeats 2000000

theorem trace_slope_ball_error {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a b x y u v t w l c : K) (r : ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hr : 0 < r) (hr1 : r < 1) (hl : ‖l‖ ≤ r^2) (hc : ‖c‖ ≤ r^3)
    (hz : ‖x/y‖ ≤ r) (hz' : ‖u/v‖ ≤ r)
    (hy : y ≠ 0) (hv : v ≠ 0)
    (eqx : y^2 = x^3+a*x+b) (equ : v^2 = u^3+a*u+b)
    (p : c*y = 1-l*x) (q : c*v = 1-l*u)
    (tan : x = u → c*(3*x^2+a) = -2*l*y ∧ c ≠ 0)
    (sum : c^2*(x+u+t) = l^2) (image : c*w = l*t-1) :
    w ≠ 0 ∧ ‖1/w‖ ≤ r^3 ∧ ‖t/w-x/y-u/v‖ ≤ r^5 := by
  obtain ⟨den,herr,_,hend⟩ := trace_slope_ball_vieta ha hb hr hr1 hl hc hz hz'
  obtain ⟨hw,hz₃,hw₃⟩ := trace_slope_ball_transfer a b x y u v t w l c hy hv eqx equ
    p q tan sum image (norm_ne_zero_iff.mp (den.trans_ne one_ne_zero))
  refine ⟨hw,by rwa [hw₃],?_⟩
  rw [hz₃,show ∀ e : K, x/y + u/v + e - x/y - u/v = e from fun e => by ring]
  exact herr

end Q484.Crystal

