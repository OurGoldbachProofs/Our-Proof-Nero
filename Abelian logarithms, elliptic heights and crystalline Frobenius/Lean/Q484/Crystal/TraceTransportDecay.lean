import Mathlib

namespace Q484.Crystal
open Filter Topology

/-- The two estimates at the successive Frobenius iterates in §7.1. -/
theorem trace_transport_decay (q : ℕ) (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (q : ℝ)^n * ((q : ℝ)*r^(q^n))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, r^(q^n) ≤ 1/2 := by
  have sub : Tendsto (fun n : ℕ => q^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  constructor
  · have h := ((tendsto_self_mul_const_pow_of_lt_one hr hr1).comp sub).const_mul (q : ℝ)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (q : ℝ) * (((q^n : ℕ) : ℝ) * r^(q^n)) = _
    rw [Nat.cast_pow,mul_left_comm]
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp sub
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
    exact le_of_lt hn

end Q484.Crystal

