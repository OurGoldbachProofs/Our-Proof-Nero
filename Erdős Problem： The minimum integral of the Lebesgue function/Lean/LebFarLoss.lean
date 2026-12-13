import LebFarLossBound
import LebFarMassOne
import LebNearGridRatio
import LebInverseMomentBase
import LebInverseKernelLoss
open Real MeasureTheory Filter
open scoped Real Topology
noncomputable section
namespace Leb
set_option maxHeartbeats 1200000

private theorem loss_cont {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (s : ℝ) :
    Continuous (fun t => K d t s) ∧
    Continuous (fun t => H b d (a (t-s)) (a (t+s))) := by
  have ca : Continuous a := by unfold a w; fun_prop
  have cf : Continuous (smoothFactor b) := by
    unfold smoothFactor
    fun_prop (disch := intro x; positivity)
  unfold K H Hd kernel
  constructor <;> fun_prop (disch := intro x; positivity)

theorem far_loss :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      paired (zeros n) (K (delta M n)) -
        paired (zeros n) (fun t s => H (h n) (delta M n) (a (t-s)) (a (t+s))) ≤ C * rate n := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hm
  refine ⟨42880*π/M,by positivity,?_⟩
  have large := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [large,eventually_ge_atTop (5:ℕ),
    (inv_delta_sq_tendsto M).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n ln hn small
  change 1 ≤ Real.log n at ln
  change M * h n * Real.log n < 1 at small
  have np : 0 < n := by omega
  have lp : 0 < Real.log n := by linarith
  have hb : 0 < h n := by unfold h; positivity
  have hd : 0 < delta M n := by unfold delta; positivity
  have sq : delta M n ^2 = M*h n*Real.log n := Real.sq_sqrt (by positivity)
  have du : delta M n ≤ 1 := by nlinarith
  have lg := a_shift_log n hn (h n) (by unfold h; gcongr; linarith)
  have da : ∀ t, density (zeros n) t ≤ w t := by
    intro t
    unfold density w
    rw [abs_mul, show p (zeros n) t = Real.cos (n*t) from cheb_prod_cos np t]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hat : ∀ j, atom (zeros n) j = w (phi (zeros n) j) / n := by
    intro j
    rw [atom,zeros_abs_deriv_grid np]
  let f := fun t s => K (delta M n) t s - H (h n) (delta M n) (a (t-s)) (a (t+s))
  have c := loss_cont hd hb
  have cf : ∀ s, Continuous fun t => f t s := fun s => (c s).1.sub (c s).2
  have bound := FarLoss.bound np hd du hb da hat f cf
    (fun t s => K_loss hb hd (abs_nonneg _) (abs_nonneg _)) lg
  apply le_trans _ (bound.trans ?_)
  · unfold paired
    rw [← Finset.sum_sub_distrib]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    let s := phi (zeros n) j
    have cd : Continuous (density (zeros n)) := by unfold density p nodal; fun_prop
    simp only [f,mul_sub]
    rw [intervalIntegral.integral_sub]
    · rw [mul_sub]
    · exact (cd.mul (c s).1).intervalIntegrable _ _
    · exact (cd.mul (c s).2).intervalIntegrable _ _
  · rw [sq]
    calc
      _ = 42880 * π / M * (Real.log n / n) := by
        unfold h; field_simp; ring
      _ ≤ _ := by
        unfold rate
        gcongr
        nlinarith

#print axioms far_loss
end Leb
