import LebInverseKernel
namespace Leb
variable {h d a u : ℝ}

theorem smoothFactor_bounds (hh : 0 < h) (ha : 0 ≤ a) :
    0 ≤ smoothFactor h a ∧ smoothFactor h a ≤ a ∧
      a - smoothFactor h a ≤ 100*h^2/(a+h) := by
  unfold smoothFactor
  set r := Real.sqrt (a^2+100*h^2)
  have hr : 0 < r := by unfold r; positivity
  have e : r^2 = a^2+100*h^2 := Real.sq_sqrt (by positivity)
  have ar : a ≤ r := by nlinarith
  have ht : h ≤ r := by nlinarith
  refine ⟨by positivity,(div_le_iff₀ hr).mpr (by nlinarith),?_⟩
  have b : a - a^2/r ≤ r-a := by
    rw [sub_le_comm]
    apply (le_div_iff₀ hr).mpr
    nlinarith [sq_nonneg (r-a)]
  apply b.trans
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (r-a)*(a+r) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ar)
    _ = _ := by nlinarith

private theorem first_loss (hh : 0 < h) (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    (a-smoothFactor h a)*u/(2*(a^2+d^2)*(u^2+d^2)) ≤
    100*(h^2/((a+h)*(a^2+d^2)*(u+d))) := by
  have e : u/(2*(u^2+d^2)) ≤ 1/(u+d) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (u-d)]
  convert div_le_div_of_nonneg_right (mul_le_mul (smoothFactor_bounds hh ha).2.2 e
    (by positivity) (by positivity)) (show 0 ≤ a^2+d^2 by positivity) using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem K_loss (hh : 0 < h) (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    0 ≤ Kraw d a u - H h d a u ∧ Kraw d a u - H h d a u ≤
      134 * (h^2/((a+h)*(a^2+d^2)*(u+d)) + h^2/((u+h)*(u^2+d^2)*(a+d))) := by
  obtain ⟨xa,ya,_⟩ := smoothFactor_bounds hh ha
  obtain ⟨xu,yu,_⟩ := smoothFactor_bounds hh hu
  have e : ∀ b : ℝ, Kd b a u - Hd h b a u =
      (a*u - smoothFactor h a*smoothFactor h u)/(2*(a^2+b^2)*(u^2+b^2)) := by
    intro b
    unfold Kd kernel Hd
    rw [← sub_div]
    ring
  have z := sub_nonneg.mpr (mul_le_mul ya yu xu ha)
  have left : 0 ≤ Kd (2*d) a u - Hd h (2*d) a u := by rw [e]; positivity
  have mono : Kd (2*d) a u - Hd h (2*d) a u ≤ Kd d a u - Hd h d a u := by
    rw [e,e]
    apply div_le_div_of_nonneg_left z (by positivity)
    gcongr <;> linarith
  unfold Kraw H
  refine ⟨by linarith,?_⟩
  have est : Kd d a u - Hd h d a u ≤
      (a-smoothFactor h a)*u/(2*(a^2+d^2)*(u^2+d^2)) +
      (u-smoothFactor h u)*a/(2*(u^2+d^2)*(a^2+d^2)) := by
    rw [e,show 2*(u^2+d^2)*(a^2+d^2)=2*(a^2+d^2)*(u^2+d^2) by ring,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr ya) (sub_nonneg.mpr yu)]
  linarith only [left,mono,est,first_loss hh hd ha hu,first_loss hh hd hu ha]
#print axioms K_loss
end Leb
