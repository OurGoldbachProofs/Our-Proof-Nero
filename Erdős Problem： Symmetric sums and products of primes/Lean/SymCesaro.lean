import SymAverageFull
open Filter Topology MeasureTheory
namespace Sym.Average

theorem one_based {f : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, f n) atTop (𝓝 v)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 v) := by
  have inv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have add := h.comp (tendsto_add_atTop_nat 1)
  have g := ((inv.const_add 1).mul add).sub (inv.mul_const (f 0))
  simp only [add_zero, one_mul, zero_mul, sub_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  have e : ∑ k ∈ Finset.range (n+1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
    rw [show Finset.range (n+1) = insert 0 (Finset.Icc 1 n) by
          ext i
          simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
          omega, Finset.sum_insert (by simp)]
  rw [e]
  field_simp
  ring
#print axioms one_based
end Sym.Average
