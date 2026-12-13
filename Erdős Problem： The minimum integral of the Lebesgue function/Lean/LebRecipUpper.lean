import LebRecipBasic
import LebRecipRadius
open Real MeasureTheory
open scoped Real
namespace Leb
variable {n : ℕ}

private theorem norm_upper {r m : ℝ} (hs : r < 1) (hm : 0 ≤ m) :
    1/(2*π)*(2/(1-r)*m) ≤ m/(1-r) := by
  have e : 1/(2*π)*(2/(1-r)*m) = (m/(1-r))/π := by ring
  rw [e]
  exact div_le_self (div_nonneg hm (sub_pos.mpr hs).le) (by linarith [pi_gt_three])

theorem smoothA_upper (hr : 0 < r n) (hs : r n < 1) (x : Fin n → ℝ) (θ : ℝ) :
    smoothA x θ ≤ massA x / (1-r n) := by
  have hp := continuous_poisson hr hs
  have d := density_cont x
  have dn : ∀ s, 0 ≤ density x s := fun _ => abs_nonneg _
  have hm : 0 ≤ massA x := intervalIntegral.integral_nonneg (by linarith [pi_pos])
    (fun s _ => dn s)
  apply le_trans _ (norm_upper hs hm)
  unfold smoothA smooth massA
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
    ((show Continuous (fun s => poisson (r n) (θ-s) * density x s) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s => 2/(1-r n) * density x s) by fun_prop).intervalIntegrable _ _)
  exact fun s _ => mul_le_mul_of_nonneg_right (poisson_upper hr hs _) (dn s)

theorem smoothB_upper (hr : 0 < r n) (hs : r n < 1) (x : Fin n → ℝ) (θ : ℝ) :
    smoothB x θ ≤ massB x / (1-r n) := by
  have nn : ∀ j, 0 ≤ atom x j := fun _ => by unfold atom w; positivity
  have hm : 0 ≤ massB x := Finset.sum_nonneg fun j _ => nn j
  apply le_trans _ (norm_upper hs hm)
  unfold smoothB massB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (poisson_upper hr hs _) (nn j)

theorem smooth_upper_of_mass (hn : 20 ≤ n) {x : Fin n → ℝ}
    (ha : massA x ≤ 8 * integral x) (hb : massB x ≤ 8 * integral x)
    (hi : integral x ≤ 100*Real.log n) (θ : ℝ) :
    massA x / (1-r n) ≤ 1600*n ∧ smoothA x θ ≤ 1600*n ∧ smoothB x θ ≤ 1600*n := by
  obtain ⟨hr,hs,he,_⟩ := recip_radius hn
  have bound : ∀ m : ℝ, m ≤ 8 * integral x → m/(1-r n) ≤ 1600*n := by
    intro m hm
    calc
      _ ≤ (800*Real.log n)/(1-r n) :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hs).le
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  exact ⟨bound _ ha,(smoothA_upper hr hs x θ).trans (bound _ ha),
    (smoothB_upper hr hs x θ).trans (bound _ hb)⟩
#print axioms smooth_upper_of_mass
end Leb
