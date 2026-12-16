import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {K V : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]
  {a : K} {C r : ℝ} {x y z : ℕ → V} {X Y Z : V}

/-- A quadratic error in the addition law becomes negligible after division
by the contracting scalar. The estimate need only hold inside the chart. -/
theorem add_limit_of_quadratic_eventually (ha : a ≠ 0) (hc : ‖a‖ < 1)
    (h : ∀ᶠ n in atTop, ‖z n - (x n + y n)‖ ≤ C * (‖a‖ ^ n * r) ^ 2)
    (hx : Tendsto (fun n => (a ^ n)⁻¹ • x n) atTop (𝓝 X))
    (hy : Tendsto (fun n => (a ^ n)⁻¹ • y n) atTop (𝓝 Y))
    (hz : Tendsto (fun n => (a ^ n)⁻¹ • z n) atTop (𝓝 Z)) :
    Z = X + Y := by
  have bound : Tendsto (fun n : ℕ => ‖a‖ ^ n * (C * r ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) hc).mul_const (C * r ^ 2)
  have err : Tendsto (fun n => (a ^ n)⁻¹ • z n -
      ((a ^ n)⁻¹ • x n + (a ^ n)⁻¹ • y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bound
    filter_upwards [h] with n hn
    rw [← smul_add, ← smul_sub, norm_smul, norm_inv, norm_pow]
    apply (inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr ha) n)).mpr
    exact hn.trans_eq (by ring)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hz.sub (hx.add hy)) err)

theorem add_limit_of_quadratic (ha : a ≠ 0) (hc : ‖a‖ < 1)
    (h : ∀ n, ‖z n - (x n + y n)‖ ≤ C * (‖a‖ ^ n * r) ^ 2)
    (hx : Tendsto (fun n => (a ^ n)⁻¹ • x n) atTop (𝓝 X))
    (hy : Tendsto (fun n => (a ^ n)⁻¹ • y n) atTop (𝓝 Y))
    (hz : Tendsto (fun n => (a ^ n)⁻¹ • z n) atTop (𝓝 Z)) :
    Z = X + Y :=
  add_limit_of_quadratic_eventually ha hc (Eventually.of_forall h) hx hy hz

end Q484.Geometry
