import GapsSieveRoughMask
import GapsSieveRoughRemove
import GapsSieveBounds
open Finset
namespace Gaps.Sieve
theorem rough_support {K p N W b : ℕ} {r H : Fin K → ℕ} (hp : p.Prime)
    (hN : 1 < N) (hr : r ∈ box K (W*p) N) (ne : roughCoeff N p b H r ≠ 0) :
    (∏ i,(r i:ℝ)) ≤ (N:ℝ)^(9/20:ℝ) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have pos : ∀ i, 0 < (r i:ℝ) := fun i => by exact_mod_cast box_pos hr i
  apply (Real.log_le_log_iff (prod_pos fun i _ => pos i) (by positivity)).mp
  rw [Real.log_prod (fun i _ => (pos i).ne'), Real.log_rpow (by positivity)]
  apply (div_le_iff₀ (Real.log_pos hn)).mp
  rw [Finset.sum_div]
  by_contra! bad
  apply ne
  apply sum_eq_zero
  intro S _
  have lt : (1:ℝ)/20 ≤ ∑ i, Real.log (insertP p r S i) / Real.log N := by
    apply le_trans ((show (1:ℝ)/20 ≤ 9/20 by norm_num).trans bad.le)
    apply sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (Real.log_pos hn).le
    exact Real.log_le_log (pos i) (by exact_mod_cast insertP_increases hp r S i)
  unfold y taper
  rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr lt) (by norm_num))), zero_mul,zero_mul]
#print axioms rough_support
end Gaps.Sieve
