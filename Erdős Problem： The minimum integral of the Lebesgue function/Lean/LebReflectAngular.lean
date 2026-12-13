import LebReflectAngularSub
import LebReflectNodal
open Real MeasureTheory Filter
open scoped Real BigOperators Interval
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

theorem paired_ae (hx : Interior x) (j : Fin n × Bool) :
    (fun t => density x t * (1 / |cos t - cos (phi x j)|)) =ᵐ[volume.restrict (Ι (-π) π)]
    (fun t => |deriv (nodal x) (x j.1)| * (|sin t| * |basis x j.1 (cos t)|)) := by
  filter_upwards [angular_ae (x j.1)] with t ht
  simp only [density, p, cos_phi hx, basis_mul_deriv hx.1 j.1, abs_mul]
  have ne := abs_ne_zero.mpr (sub_ne_zero.mpr ht)
  field_simp

theorem paired_int (hn : 2 ≤ n) (hx : Interior x) (j : Fin n × Bool) :
    IntervalIntegrable (fun t => density x t * (1 / |cos t - cos (phi x j)|)) volume (-π) π := by
  apply (intervalIntegrable_congr_ae (paired_ae hx j)).mpr
  exact (continuous_const.mul (continuous_sin.abs.mul
    ((angular_cont x j.1).comp continuous_cos))).intervalIntegrable _ _

set_option maxHeartbeats 900000 in
theorem angular_one (hx : Interior x) (j : Fin n × Bool) :
    atom x j * (∫ t in (-π)..π, density x t * (1 / |cos t - cos (phi x j)|)) =
      2 * ∫ y in (-1:ℝ)..1, |basis x j.1 y| := by
  rw [intervalIntegral.integral_congr_ae_restrict (paired_ae hx j),
      intervalIntegral.integral_const_mul, atom_eq hx, ← mul_assoc,
      one_div, inv_mul_cancel₀ (abs_ne_zero.mpr (nodal_deriv_ne hx.1 j.1)),
      one_mul]
  exact angular_subst (f := fun y => |basis x j.1 y|) (angular_cont x j.1)

theorem integral_paired (hn : 2 ≤ n) (hx : Interior x) :
    integral x = (1/4:ℝ) * paired x (fun t s => 1 / |cos t - cos s|) := by
  unfold integral lebesgue paired
  simp_rw [angular_one hx]
  rw [Fintype.sum_prod_type, intervalIntegral.integral_finsetSum
    (f := fun j y => |basis x j y|) (fun i _ => (angular_cont x i).intervalIntegrable _ _)]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem mass_product (hn : 2 ≤ n) (hx : Interior x) :
    massA x * massB x ≤ 8 * integral x := by
  rw [integral_paired hn hx, ← mul_assoc, show (8:ℝ)*(1/4)=2 by norm_num]
  unfold massB paired
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (massA x), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by rw [atom_eq hx]; positivity)
  rw [← intervalIntegral.integral_const_mul]
  have cont : Continuous (density x) :=
    (continuous_sin.mul ((nodal_diff x).continuous.comp continuous_cos)).abs
  apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (cont.intervalIntegrable _ _) ((paired_int hn hx j).const_mul 2)
  intro t _
  rw [cos_phi hx]
  by_cases h : cos t = x j.1
  · simp [density,p,h,basis_mul_deriv hx.1 j.1]
  have bound : |cos t - x j.1| ≤ 2 := abs_le.mpr ⟨by linarith [neg_one_le_cos t,(hx.2 j.1).2],
    by linarith [cos_le_one t,(hx.2 j.1).1]⟩
  have pos := abs_pos.mpr (sub_ne_zero.mpr h)
  have nonneg : 0 ≤ density x t := abs_nonneg _
  field_simp
  nlinarith
#print axioms mass_product
end Leb
