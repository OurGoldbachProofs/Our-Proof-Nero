import Mathlib
open Filter Topology Real
namespace Leb
theorem coeff_sum : HasSum (fun k : ℕ => 1 / ((2*((k:ℝ)+1))^2-1)) (1/2 : ℝ) := by
  have h : Tendsto (fun n : ℕ => 2 * (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  swap
  · intro k
    apply div_nonneg (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have eq (n : ℕ) : (∑ k ∈ Finset.range n, 1 / ((2*((k:ℝ)+1))^2-1)) =
      1 / 2 - 1 / (2 * (2 * (n:ℝ) + 1)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have pos : 0 < (2 * ((n:ℝ) + 1))^2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [show (2 * ((n:ℝ) + 1))^2 - 1 = (2*n+1)*(2*((n:ℝ)+1)+1) by ring]
      field_simp
      ring
  simp_rw [eq]
  simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (h.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
end Leb
