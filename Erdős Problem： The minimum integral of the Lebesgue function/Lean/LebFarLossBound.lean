import LebFarLossPoint
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb.FarLoss

theorem bound {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {d b : ℝ} (hd : 0 < d) (du : d ≤ 1) (hb : 0 < b)
    (da : ∀ t, density x t ≤ w t)
    (hat : ∀ j, atom x j = w (phi x j) / n)
    (f : ℝ → ℝ → ℝ)
    (cf : ∀ s, Continuous fun t => f t s)
    (hf : ∀ t s, 0 ≤ f t s ∧ f t s ≤ 134 *
      (b^2/((a (t-s)+b)*(a (t-s)^2+d^2)*(a (t+s)+d)) +
       b^2/((a (t+s)+b)*(a (t+s)^2+d^2)*(a (t-s)+d))))
    (grid : ∀ s : ℝ, (∫ t in (-π)..π, 1 / (a (t - s) + b)) ≤ 4 * π * Real.log n ∧
       (∫ t in (-π)..π, 1 / (a (t + s) + b)) ≤ 4 * π * Real.log n) :
    paired x f ≤ 2 * (134 * (2 * b^2 / d^2) * (8 * π * Real.log n)) := by
  have hnn : (0 : ℝ) < n := by positivity
  have hw : ∀ t, 0 ≤ a t := fun _ => abs_nonneg _
  have hu : ∀ t, a t ≤ 1 := fun _ => abs_sin_le_one _
  have c : Continuous a := by unfold a w; fun_prop
  have cden : Continuous (density x) := by unfold density p nodal; fun_prop
  let m := 134 * (2 * b^2 / d^2)
  have single (j : Fin n × Bool) :
      atom x j * (∫ t in (-π)..π, density x t * f t (phi x j)) ≤
        m * (8 * π * Real.log n) / n := by
    let s := phi x j
    rw [hat,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hnn.le
    rw [← intervalIntegral.integral_const_mul]
    have cp : Continuous fun t => 1 / (a (t-s)+b) :=
      continuous_const.div ((c.comp (continuous_id.sub continuous_const)).add continuous_const)
        (fun t => (add_pos_of_nonneg_of_pos (hw (t-s)) hb).ne')
    have cq : Continuous fun t => 1 / (a (t+s)+b) :=
      continuous_const.div ((c.comp (continuous_id.add continuous_const)).add continuous_const)
        (fun t => (add_pos_of_nonneg_of_pos (hw (t+s)) hb).ne')
    calc
      _ ≤ ∫ t in (-π)..π, m * (1/(a (t-s)+b) + 1/(a (t+s)+b)) := by
        apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((continuous_const.mul (cden.mul (cf s))).intervalIntegrable _ _)
          ((continuous_const.mul (cp.add cq)).intervalIntegrable _ _)
        intro t _
        have e := sin_product t s
        have z : w s * density x t ≤ a (t-s)^2 + a (t+s)^2 :=
          (mul_le_mul_of_nonneg_left (da t) (abs_nonneg _)).trans (by rwa [mul_comm])
        have e₁ := part (hw (t-s)) (hw (t+s)) (hu _) hd du hb z
        have e₂ := part (hw (t+s)) (hw (t-s)) (hu _) hd du hb (z.trans_eq (add_comm _ _))
        change w s * (density x t * f t s) ≤ _
        rw [← mul_assoc]
        apply le_trans (mul_le_mul_of_nonneg_left (hf t s).2
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        change w s * density x t * _ ≤ 134 * (2*b^2/d^2) * (1/(a (t-s)+b) + 1/(a (t+s)+b))
        linear_combination 134*e₁ + 134*e₂
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          (cp.intervalIntegrable _ _) (cq.intervalIntegrable _ _)]
        apply mul_le_mul_of_nonneg_left _ (by unfold m; positivity)
        linarith [(grid s).1,(grid s).2]
  unfold paired
  apply le_trans (Finset.sum_le_sum fun j _ => single j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  unfold m
  exact le_of_eq (by field_simp)
#print axioms bound
end Leb.FarLoss
