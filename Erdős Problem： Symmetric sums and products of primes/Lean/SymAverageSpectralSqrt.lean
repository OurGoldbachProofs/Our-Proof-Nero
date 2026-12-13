import Mathlib

open Filter Topology
namespace Sym.Average

theorem abs_of_squares (a : ℕ → ℂ)
    (lim : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, star (a j) * a j) / n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖a j‖) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, ‖a j‖ ^ 2) / (n : ℝ))
      atTop (𝓝 0) := by
    have he (n : ℕ) : (∑ j ∈ Finset.range n, star (a j) * a j) / (n : ℂ) =
        (((∑ j ∈ Finset.range n, ‖a j‖ ^ 2) / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_eq_conj_mul_self, mul_comm]
    simp_rw [he] at lim
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp lim
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hs
  apply Real.le_sqrt_of_sq_le
  have hc : (∑ j ∈ Finset.range n, ‖a j‖) ^ 2 ≤
      (n : ℝ) * ∑ j ∈ Finset.range n, ‖a j‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun _ => (1 : ℝ)) (fun j => ‖a j‖)
  cases n with
  | zero => simp
  | succ n =>
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : 0 < ((n.succ : ℝ) ^ 2))).mpr
    exact hc.trans_eq (by field_simp)

#print axioms abs_of_squares
end Sym.Average
