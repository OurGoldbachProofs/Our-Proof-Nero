import Q484.Crystal.TraceSlopeBallCoords
import Q484.Crystal.TraceSlopeBallIterate

namespace Q484.Crystal
variable {G K : Type*} [AddCommGroup G] [NormedField K] [IsUltrametricDist K]

def traceSlopeBallGood (x y : G → K) (P Q : G) : Prop :=
  Q = 0 ∨ y Q ≠ 0 ∧ ‖1 / y Q‖ ≤ ‖x P / y P‖^3

theorem trace_slope_ball_x (a b : K) (x y : G → K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx0 : x 0 = 0) (eq : ∀ Q, Q ≠ 0 → y Q^2 = x Q^3 + a*x Q + b)
    (P : G) (hP : P ≠ 0) (N : ℕ) (hN : N • P = 0) (hn : (N : K) ≠ 0)
    (hu : ‖(N : K)‖ ≤ 1)
    (step : 1 < ‖x P‖ → ∀ Q, traceSlopeBallGood x y P Q →
      ‖x Q / y Q‖ ≤ ‖x P / y P‖ →
      traceSlopeBallGood x y P (P+Q) ∧
      ‖x (P+Q)/y (P+Q) - x P/y P - x Q/y Q‖ ≤ ‖x P/y P‖^5) :
    ‖x P‖ ≤ 1 / ‖(N : K)‖^2 := by
  have hpos := norm_pos_iff.mpr hn
  apply (le_div_iff₀ (pow_pos hpos 2)).mpr
  rcases le_or_gt ‖x P‖ 1 with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _)
      ((pow_le_of_le_one hpos.le hu (show (2 : ℕ) ≠ 0 by decide)).trans hu)).trans h
  obtain ⟨_,hp,hr,he,_,_⟩ := trace_slope_ball_coords a b (x P) (y P) ha hb (eq P hP) h
  have bound : ‖(N : K)‖ ≤ ‖x P/y P‖^4 :=
    trace_slope_ball_torsion_good (fun Q => x Q / y Q) P (traceSlopeBallGood x y P)
      (by rw [hx0,zero_div]) hr (Or.inl rfl) (step h) N hN hp
  have small : ‖(N : K)‖ ≤ ‖x P/y P‖ :=
    bound.trans (pow_le_of_le_one hp.le hr.le (by decide))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le small 2)
    (norm_nonneg (x P))).trans he.le

end Q484.Crystal
