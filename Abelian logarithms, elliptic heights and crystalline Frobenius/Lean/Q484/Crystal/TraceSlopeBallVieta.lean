import Mathlib

namespace Q484.Crystal
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {a b l : K}

theorem trace_slope_ball_vieta_error (c : K)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hl : ‖l‖ < 1) :
    ‖1+a*l^2+b*l^3‖ = 1 ∧
      ‖(2*a*l*c+3*b*l^2*c)/(1+a*l^2+b*l^3)‖ ≤ ‖l‖ * ‖c‖ := by
  have shrink {x : K} (hx : ‖x‖ ≤ 1) (y : K) : ‖x*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have sq : ‖l^2‖ ≤ ‖l‖ := by rw [pow_two]; exact shrink hl.le l
  have cube : ‖l^3‖ ≤ ‖l‖ := by
    rw [pow_succ]
    exact shrink (sq.trans hl.le) l
  have small : ‖a*l^2+b*l^3‖ < ‖(1 : K)‖ := by
    rw [norm_one]
    exact ((norm_add_le_max _ _).trans (max_le ((shrink ha _).trans sq)
      ((shrink hb _).trans cube))).trans_lt hl
  have den : ‖1+a*l^2+b*l^3‖ = 1 := by
    rw [add_assoc,norm_add_eq_max_of_norm_ne_norm small.ne',max_eq_left small.le,norm_one]
  have h2 : ‖(2 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 2
  have h3 : ‖(3 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 3
  refine ⟨den,?_⟩
  rw [norm_div,den,div_one]
  apply (norm_add_le_max _ _).trans
  apply max_le
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (shrink ((shrink h2 a).trans ha) l) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((shrink ((shrink h3 b).trans hb) (l^2)).trans sq) (norm_nonneg _)

theorem trace_slope_ball_vieta {c u v : K} {r : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1)
    (hl : ‖l‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    let e := (2*a*l*c+3*b*l^2*c)/(1+a*l^2+b*l^3)
    ‖1+a*l^2+b*l^3‖ = 1 ∧ ‖e‖ ≤ r^5 ∧ ‖u+v+e‖ ≤ r ∧ ‖l*(u+v+e)-c‖ ≤ r^3 := by
  intro e
  obtain ⟨den,bound⟩ := trace_slope_ball_vieta_error c ha hb
    (hl.trans_lt (pow_lt_one₀ hr.le hr1 (by decide)))
  have he : ‖e‖ ≤ r^5 := by
    apply bound.trans
    exact (mul_le_mul hl hc (norm_nonneg _) (sq_nonneg r)).trans_eq (pow_add r 2 3).symm
  have hz : ‖u+v+e‖ ≤ r :=
    (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le hu hv))
      (he.trans (pow_le_of_le_one hr.le hr1.le (by decide))))
  refine ⟨den,he,hz,?_⟩
  rw [sub_eq_add_neg]
  apply (norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul]
  exact max_le ((mul_le_mul hl hz (norm_nonneg _) (sq_nonneg r)).trans_eq
    (pow_succ r 2).symm) hc

end Q484.Crystal
