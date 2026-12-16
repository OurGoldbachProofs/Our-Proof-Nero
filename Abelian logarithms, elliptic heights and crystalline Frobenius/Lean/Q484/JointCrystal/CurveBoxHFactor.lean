import Q484.HeightGrid.HValueUnit

namespace Q484.JointCrystal
open Q484.HeightGrid PowerSeries
noncomputable section
set_option maxHeartbeats 1600000
variable {K : Type*} [NormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem curveBoxHCmul (x : K) {P : PowerSeries K} {t : K}
    (h : Summable (fun n : ℕ => ‖P.coeff n * t^n‖)) :
    Summable (fun n : ℕ => ‖(C x * P).coeff n * t^n‖) ∧
    hValue (C x * P) t = x * hValue P t := by
  constructor
  · simpa only [coeff_C_mul, mul_assoc, norm_mul] using h.mul_left ‖x‖
  · simp only [hValue, coeff_C_mul, mul_assoc, tsum_mul_left]

private theorem curveBoxHOneSub (x : K) {P : PowerSeries K} {t : K}
    (h : Summable (fun n : ℕ => ‖P.coeff n * t^n‖)) :
    Summable (fun n : ℕ => ‖(1-C x * P).coeff n * t^n‖) ∧
    hValue (1-C x * P) t = 1 - x * hValue P t := by
  have h₁ : Summable (fun n : ℕ => ‖(1 : PowerSeries K).coeff n * t^n‖) := by
    apply (summable_nat_add_iff 1).mp
    simp [coeff_one]
  obtain ⟨hp,he⟩ := curveBoxHCmul x h
  constructor
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (h₁.add hp)
    rw [map_sub, sub_mul]
    exact norm_sub_le _ _
  · rw [← he, ← hValue_one t]
    simp only [hValue, map_sub, sub_mul, h₁.of_norm.tsum_sub hp.of_norm]

omit [CompleteSpace K] in
private theorem curveBoxHNeg (P : PowerSeries K) (t : K) :
    hValue (-P) t = -hValue P t := by
  simp only [hValue, map_neg, neg_mul, tsum_neg]

theorem curveBoxHFactor [CharZero K] {q r s a : PowerSeries K} {x y m t : K} {A B : ℝ}
    (ha : a * (1 - C x * q) = -(1 - C y * r)) (hs : s*q = -(2*r))
    (hqB : ∀ n, ‖q.coeff n‖ ≤ A*B^n) (hrB : ∀ n, ‖r.coeff n‖ ≤ A*B^n)
    (hsB : ∀ n, ‖s.coeff n‖ ≤ A*B^n) (haB : ∀ n, ‖a.coeff n‖ ≤ A*B^n)
    (hB : 0 ≤ B) (ht : B*‖t‖ < 1)
    (hq : hValue q t ≠ 0) (hr : hValue r t ≠ 0) (hx : (hValue q t)⁻¹ ≠ x) :
    hValue (-(s*C m+a)) t =
      -hValue s t * (m + ((hValue r t)⁻¹-y)/(2*((hValue q t)⁻¹-x))) := by
  have sq := hValue_summable hqB hB ht
  have sr := hValue_summable hrB hB ht
  have ss := hValue_summable hsB hB ht
  have sa := hValue_summable haB hB ht
  obtain ⟨sx,ex⟩ := curveBoxHOneSub x sq
  have ea := congrArg (fun P => hValue P t) ha
  rw [hValue_mul sa sx, ex, curveBoxHNeg, (curveBoxHOneSub y sr).2] at ea
  have es := congrArg (fun P => hValue P t) hs
  have hc : C (2 : K) = (2 : PowerSeries K) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rw [hValue_mul ss sq, curveBoxHNeg, ← hc, (curveBoxHCmul 2 sr).2] at es
  have ev : hValue a t = hValue s t * (((hValue r t)⁻¹-y)/(2*((hValue q t)⁻¹-x))) := by
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))]
    apply mul_right_cancel₀ (mul_ne_zero hq hr)
    calc
      _ = 2 * hValue r t * (hValue a t * (1 - x * hValue q t)) := by field_simp <;> ring
      _ = (hValue s t * hValue q t) * (1 - y * hValue r t) := by rw [ea, es]; ring
      _ = _ := by field_simp <;> ring
  obtain ⟨sm,em⟩ := curveBoxHCmul m ss
  have hadd : hValue (C m*s+a) t = hValue (C m*s) t + hValue a t := by
    simp only [hValue, map_add, add_mul, sm.of_norm.tsum_add sa.of_norm]
  rw [curveBoxHNeg, mul_comm s, hadd, em, ev]
  ring

end
end Q484.JointCrystal

