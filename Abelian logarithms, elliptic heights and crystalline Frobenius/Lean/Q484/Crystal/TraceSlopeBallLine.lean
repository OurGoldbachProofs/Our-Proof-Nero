import Mathlib

namespace Q484.Crystal
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

noncomputable def traceSlopeBallDen (a b z₂ w₁ w₂ : K) : K :=
  1 - a*z₂*(w₁+w₂) - b*(w₁^2+w₁*w₂+w₂^2)

noncomputable def traceSlopeBallLine (a b z₁ z₂ w₁ w₂ : K) : K :=
  (z₁^2+z₁*z₂+z₂^2+a*w₁^2) / traceSlopeBallDen a b z₂ w₁ w₂

private theorem trace_ball_add {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r :=
  (norm_add_le_max x y).trans (max_le hx hy)

private theorem trace_ball_mul {x y : K} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x*y‖ ≤ r*s := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem trace_ball_quad {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x^2+x*y+y^2‖ ≤ r^2 := by
  simp only [pow_two]
  exact trace_ball_add (trace_ball_add (trace_ball_mul hx hx) (trace_ball_mul hx hy))
    (trace_ball_mul hy hy)

private theorem trace_ball_sub_unit {x y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) :
    ‖x-y‖ = 1 := by
  have ne : ‖x‖ ≠ ‖-y‖ := by rw [hx,norm_neg]; exact hy.ne'
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm ne,hx,norm_neg,max_eq_left hy.le]

theorem trace_slope_ball_line (a b z₁ z₂ w₁ w₂ : K) (r : ℝ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1)
    (hz₁ : ‖z₁‖ ≤ r) (hz₂ : ‖z₂‖ ≤ r) (hw₁ : ‖w₁‖ ≤ r^3) (hw₂ : ‖w₂‖ ≤ r^3)
    (h₁ : w₁ = z₁^3 + a*z₁*w₁^2 + b*w₁^3)
    (h₂ : w₂ = z₂^3 + a*z₂*w₂^2 + b*w₂^3) :
    let l := traceSlopeBallLine a b z₁ z₂ w₁ w₂
    ‖traceSlopeBallDen a b z₂ w₁ w₂‖ = 1 ∧ ‖l‖ ≤ r^2 ∧
      w₁-l*z₁ = w₂-l*z₂ ∧ ‖w₁-l*z₁‖ ≤ r^3 := by
  have small : r^3 ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr1.le (by decide : 1 ≤ 3)
  have strict : r^2 < 1 := pow_lt_one₀ hr.le hr1 (by decide)
  have u := hw₁.trans small
  have v := hw₂.trans small
  have az : ‖a*z₂‖ ≤ r := by simpa only [one_mul] using trace_ball_mul ha hz₂
  have ha' : ‖a*z₂*(w₁+w₂)‖ ≤ r^2 := by
    rw [pow_two]
    exact trace_ball_mul az (trace_ball_add u v)
  have hb' : ‖b*(w₁^2+w₁*w₂+w₂^2)‖ ≤ r^2 := by
    simpa only [one_mul] using trace_ball_mul hb (trace_ball_quad u v)
  have den : ‖traceSlopeBallDen a b z₂ w₁ w₂‖ = 1 :=
    trace_ball_sub_unit (trace_ball_sub_unit (norm_one : ‖(1 : K)‖ = 1)
      (ha'.trans_lt strict)) (hb'.trans_lt strict)
  have nz : traceSlopeBallDen a b z₂ w₁ w₂ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [den]; exact one_ne_zero)
  let l := traceSlopeBallLine a b z₁ z₂ w₁ w₂
  have bound : ‖l‖ ≤ r^2 := by
    unfold l traceSlopeBallLine
    rw [norm_div,den,div_one]
    refine trace_ball_add (trace_ball_quad hz₁ hz₂) ?_
    simpa only [one_mul,pow_two] using trace_ball_mul ha (trace_ball_mul u u)
  refine ⟨den,bound,?_,?_⟩
  · have hl : l * traceSlopeBallDen a b z₂ w₁ w₂ = z₁^2+z₁*z₂+z₂^2+a*w₁^2 :=
      div_mul_cancel₀ _ nz
    change w₁-l*z₁ = w₂-l*z₂
    apply mul_right_cancel₀ nz
    unfold traceSlopeBallDen at hl ⊢
    linear_combination h₁ - h₂ - (z₁-z₂)*hl
  · change ‖w₁-l*z₁‖ ≤ r^3
    rw [sub_eq_add_neg]
    apply trace_ball_add hw₁
    rw [norm_neg,show r^3 = r^2*r by ring]
    exact trace_ball_mul bound hz₁

end Q484.Crystal

