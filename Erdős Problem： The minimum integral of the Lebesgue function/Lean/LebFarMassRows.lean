import LebFarMassOne
import LebInverseKernel
open Real MeasureTheory Filter intervalIntegral
open scoped Real
noncomputable section
namespace Leb

theorem invW_log (n : ℕ) (hn : 5 ≤ n) (d : ℝ) (hd : 1/(n:ℝ) ≤ d) :
    (∫ t in (-π)..π, 1 / (w t + d)) ≤ 4 * π * Real.log n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ci := contInvA (show 0 < d from lt_of_lt_of_le (by positivity) hd)
  have eq : (fun t => 1 / (w t + d)) = fun t => invA d (2*t) := by
    ext t; simp [invA,a]
  rw [eq,integral_comp_mul_left _ (show (2:ℝ) ≠ 0 by norm_num),
    ← integral_add_adjacent_intervals (ci.intervalIntegrable (2 * -π) 0)
      (ci.intervalIntegrable 0 (2*π)),smul_eq_mul]
  have e (t : ℝ) : (∫ x in t..t+2*π, invA d x) ≤ 4*π*Real.log n := by
    rw [(invA_period d).intervalIntegral_add_eq t (-π),show -π+2*π=π by ring]
    exact invA_log n hn d hd
  have l := e (2 * -π)
  have r := e 0
  rw [show 2 * -π + 2 * π = 0 by ring] at l
  rw [zero_add] at r
  linarith

theorem w_sum_le_a (t s : ℝ) : w t ≤ a (t-s) + a (t+s) := by
  unfold a w
  conv_lhs => rw [show t = (t-s)/2+(t+s)/2 by ring, Real.sin_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

def sumA (d t s : ℝ) := invA d (t-s) + invA d (t+s)
theorem sumA_cont {d : ℝ} (dp : 0 < d) (t : ℝ) : Continuous (sumA d t) :=
  ((contInvA dp).comp (continuous_const.sub continuous_id)).add
    ((contInvA dp).comp (continuous_const.add continuous_id))

theorem sumA_log (n : ℕ) (hn : 5 ≤ n) (d : ℝ) (hd : 1/(n:ℝ) ≤ d) (t : ℝ) :
    (∫ s in (-π)..π, sumA d t s) ≤ 8 * π * Real.log n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ci := contInvA (show 0 < d from lt_of_lt_of_le (by positivity) hd)
  have eq (s : ℝ) : sumA d t s = invA d (s-t) + invA d (s+t) := by
    unfold sumA invA a w
    rw [show t-s = -(s-t) by ring,neg_div,sin_neg,abs_neg,add_comm t s]
  simp_rw [eq]
  have m : Continuous (fun s => invA d (s-t)) := ci.comp (continuous_id.sub continuous_const)
  have p : Continuous (fun s => invA d (s+t)) := ci.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (m.intervalIntegrable _ _) (p.intervalIntegrable _ _)]
  obtain ⟨l,r⟩ := a_shift_log n hn d hd t
  unfold invA; linarith
theorem sumA_major {d : ℝ} (dp : 0 < d) (t s : ℝ) :
    2*K d t s * (w t + d) ≤ 4 * sumA d t s ∧
    2*K d t s * w s ≤ 4 * sumA d t s := by
  have h1 : 0 ≤ a (t-s) := abs_nonneg _
  have h2 : 0 ≤ a (t+s) := abs_nonneg _
  have e : 2*K d t s ≤ 4 / ((a (t-s)+d)*(a (t+s)+d)) := by
    have hk : K d t s ≤ 2 / ((a (t-s)+d)*(a (t+s)+d)) := K_le dp h1 h2
    simp only [div_eq_mul_inv] at hk ⊢
    linarith
  have aux (z : ℝ) (hz : 0 ≤ z) (le : z ≤ a (t-s)+a (t+s)+2*d) :
      2*K d t s * z ≤ 4 * sumA d t s := by
    apply (mul_le_mul_of_nonneg_right e hz).trans
    unfold sumA invA
    have p : 0 < a (t-s)+d := by positivity
    have q : 0 < a (t+s)+d := by positivity
    field_simp
    linarith
  refine ⟨aux _ (add_nonneg (abs_nonneg _) dp.le) (by linarith [w_sum_le_a t s]),aux _ (abs_nonneg _) ?_⟩
  have h := w_sum_le_a s t
  rw [add_comm s t,show a (s-t) = a (t-s) by unfold a w; rw [show s-t = -(t-s) by ring,neg_div,sin_neg,abs_neg]] at h
  linarith

end Leb
