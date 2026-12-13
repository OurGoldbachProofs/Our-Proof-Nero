import LebFarWeight
import LebRecipMom
import LebRecipFirstAnalytic
open Real MeasureTheory Filter
open scoped Real Topology
namespace Leb
theorem far_weight_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (∀ t : ℝ, |smooth (r n) w t - w t| ≤ C * h n * Real.log n) ∧
    (∫ t in (-π)..π, |smooth (r n) w t - w t|) ≤ C * h n := by
  have hlim : Tendsto h atTop (𝓝 0) := by
    have lim := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 10
    unfold h
    simpa [Function.comp_def,mul_div_assoc] using lim
  refine ⟨200,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hl hs
  change 1 ≤ Real.log n at hl
  have hp : 0 < h n := by
    have : 0 < Real.log n := by linarith
    unfold h
    positivity
  have rp : 0 < r n := Real.exp_pos _
  have rs : r n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
  refine Weight.estimate hl hp (poisson_continuous _ rp rs) ?_
    ?_ (poisson_first_moment _ hp hs.le) (poisson_second_moment _ hp hs.le)
  · intro t
    unfold poisson
    exact div_nonneg (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) rp.le,sq_nonneg (1-r n)])
  · intro t
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simpa [poisson] using poisson_eval rp rs t 1
#print axioms far_weight_error
end Leb

