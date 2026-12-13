import LebBase
open Real MeasureTheory
noncomputable section
namespace Leb

private theorem grid_int_dom {u v : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v)
    (le : ∀ s, |u s| ≤ v s) :
    |∫ s in (-π)..π, u s| ≤ ∫ s in (-π)..π, v s := by
  have ord := neg_le_self Real.pi_pos.le
  rw [abs_le]
  have aux := intervalIntegral.integral_mono_on ord (cv.neg.intervalIntegrable (μ := volume) _ _)
    (cu.intervalIntegrable _ _) (fun s _ => (abs_le.mp (le s)).1)
  change (∫ s in (-π)..π, -(v s)) ≤ _ at aux
  rw [intervalIntegral.integral_neg] at aux
  exact ⟨aux, intervalIntegral.integral_mono_on ord (cu.intervalIntegrable _ _)
    (cv.intervalIntegrable _ _) (fun s _ => (abs_le.mp (le s)).2)⟩

theorem grid_error {n : ℕ} (hn : 0 < n) (f g P : ℝ → ℝ)
    (cf : Continuous f) (cg : Continuous g) (cp : Continuous P) (pos : ∀ s, 0 ≤ P s)
    (ip : (∫ s in (-π)..π, P s) ≤ 10)
    (sp : (∑ j : Fin n × Bool, P (phi (zeros n) j)) / n ≤ 10)
    (err : ∀ s, |f s - g s| ≤ 2/n + |P s| *(4/n))
    (q : (∑ j : Fin n × Bool, f (phi (zeros n) j)) / n = (1/π) * (∫ s in (-π)..π, f s))
    (z : (∫ s in (-π)..π, f s * |Real.cos (n*s)|) = (2/π) * (∫ s in (-π)..π, f s)) :
    |(∑ j : Fin n × Bool, g (phi (zeros n) j)) / n - (1/π) * (∫ s in (-π)..π, g s)| ≤ 200/n ∧
    |(∫ s in (-π)..π, g s * |Real.cos (n*s)|) - (2/π) * (∫ s in (-π)..π, g s)| ≤ 200/n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e (s : ℝ) : |g s - f s| ≤ 2/n + P s*(4/n) := by
    rw [abs_sub_comm,← abs_of_nonneg (pos s)]
    exact err s
  have v : Continuous (fun s => 2/n + P s*(4/n)) := by fun_prop
  have bound : (∫ s in (-π)..π, 2/n + P s*(4/n)) ≤ 60/n := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun s => P s * (4/n)) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_mul_const]
    field_simp
    linarith [Real.pi_lt_four]
  have d := (grid_int_dom (u := fun s => g s - f s) (by fun_prop) v e).trans bound
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _)] at d
  have comp (a b x y t : ℝ) (ex : b = t*y) (dt : |t| ≤ 1)
      (ab : |a-b| ≤ 60/n) (xy : |x-y| ≤ 60/n) : |a-t*x| ≤ 200/n := by
    rw [show a-t*x = (a-b)-t*(x-y) by rw [ex]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have r := mul_le_mul dt xy (abs_nonneg _) zero_le_one
    have r' : 0 < 1/(n:ℝ) := by positivity
    apply (add_le_add ab r).trans
    field_simp
    <;> norm_num
  constructor
  · refine comp _ _ _ _ _ q ?_ ?_ d
    · rw [abs_of_pos (by positivity),div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [← sub_div,abs_div,abs_of_pos h,← Finset.sum_sub_distrib]
    apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h.le).trans
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => e (phi (zeros n) j))) h.le).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ h.le
    rw [show (n:ℝ)*2*(2/n) = 4 by field_simp; ring]
    rw [show (∑ j : Fin n × Bool, P (phi (zeros n) j)) * (4/n) = 4*((∑ j : Fin n × Bool, P (phi (zeros n) j))/n) by ring]
    linarith
  · refine comp _ _ _ _ _ z ?_ ?_ d
    · rw [abs_of_pos (by positivity),div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [← intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine (grid_int_dom (by fun_prop) v ?_).trans bound
    intro s
    rw [← sub_mul,abs_mul,abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (e s)
#print axioms grid_error
end Leb
