import LebBase
open Real Filter
open scoped Real BigOperators Topology
noncomputable section
namespace Leb.Examples

theorem log_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∑ i ∈ Finset.range n, (1/(2*t+1)) ^ (2*i+1) / (2*i+1)) ≤
      1/2 * Real.log ((t+1)/t) ∧
    1/2 * Real.log ((t+1)/t) ≤
      (∑ i ∈ Finset.range n, (1/(2*t+1)) ^ (2*i+1) / (2*i+1)) +
      (1/(2*t+1)) ^ (2*n+1) / (1 - (1/(2*t+1)) ^ 2) := by
  have small : 1/(2*t+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 < 1/(2*t+1) := by positivity
  have eq : (1+1/(2*t+1))/(1-1/(2*t+1)) = (t+1)/t := by
    field_simp; ring
  have lower := Real.sum_range_le_log_div hp.le small n
  have upper := Real.sum_range_sub_log_div_le (show |1/(2*t+1)| < 1 by rwa [abs_of_pos hp]) n
  rw [eq] at lower
  rw [eq,abs_of_pos hp] at upper
  exact ⟨lower,by linarith only [(abs_le.mp upper).2]⟩

set_option maxHeartbeats 800000 in
theorem correction_step {t : ℝ} (ht : 0 < t) :
    0 ≤ (2*t/(2*t+1))*Real.log ((t+1)/t) - 1/(t+1) + 1/(12*t^2) - 1/(12*(t+1)^2) ∧
    (2*t/(2*t+1))*Real.log ((t+1)/t) - 1/(t+1) + 1/(12*t^2) - 1/(12*(t+1)^2) ≤
      1/(4*t^3) - 1/(4*(t+1)^3) := by
  obtain ⟨lo,hi⟩ := log_step ht 2
  norm_num [Finset.sum_range_succ] at lo hi
  have p : 0 < 2*t/(2*t+1) := by positivity
  have low : 2/(2*t+1)+2/(3*(2*t+1)^3) ≤ Real.log ((t+1)/t) := by
    convert (show 2 * (1/(2*t+1)+(1/(2*t+1))^3/3) ≤ Real.log ((t+1)/t) by
      norm_num; linarith only [lo]) using 1
    field_simp
  have high : Real.log ((t+1)/t) ≤ 2/(2*t+1)+2/(3*(2*t+1)^3) +
      1/(2*t*(t+1)*(2*t+1)^3) := by
    have denom : 1-(1/(2*t+1))^2 = 4*t*(t+1)/(2*t+1)^2 := by field_simp; ring
    have aux : Real.log ((t+1)/t) ≤
        2 * (1/(2*t+1)+(1/(2*t+1))^3/3+(1/(2*t+1))^5/(1-(1/(2*t+1))^2)) := by
      norm_num; linarith only [hi]
    rw [denom] at aux
    convert aux using 1
    field_simp; ring
  constructor
  · have e : (2*t/(2*t+1))*(2/(2*t+1)+2/(3*(2*t+1)^3)) -
        1/(t+1) + 1/(12*t^2) - 1/(12*(t+1)^2) =
        (1+10*t+28*t^2+36*t^3+16*t^4)/(12*t^2*(t+1)^2*(2*t+1)^4) := by
      field_simp; ring
    have hp : 0 ≤ (1+10*t+28*t^2+36*t^3+16*t^4)/(12*t^2*(t+1)^2*(2*t+1)^4) := by
      positivity
    linarith only [e, hp, mul_le_mul_of_nonneg_left low p.le]
  · have e : 1/(4*t^3)-1/(4*(t+1)^3) -
        ((2*t/(2*t+1))*(2/(2*t+1)+2/(3*(2*t+1)^3)+1/(2*t*(t+1)*(2*t+1)^3)) -
        1/(t+1) + 1/(12*t^2) - 1/(12*(t+1)^2)) =
        (3+32*t+142*t^2+334*t^3+464*t^4+368*t^5+128*t^6)/
          (12*t^3*(t+1)^3*(2*t+1)^4) := by
      field_simp; ring
    have hp : 0 ≤ (3+32*t+142*t^2+334*t^3+464*t^4+368*t^5+128*t^6)/
          (12*t^3*(t+1)^3*(2*t+1)^4) := by positivity
    linarith only [e, hp, mul_le_mul_of_nonneg_left high p.le]

#print axioms correction_step
end Leb.Examples
