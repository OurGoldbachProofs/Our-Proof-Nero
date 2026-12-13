import Mathlib

open Filter Asymptotics
namespace Gaps
theorem dyadic_pnt :
    ∀ᶠ N : ℕ in atTop,
      0.999 * N / Real.log N ≤ (Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N ∧
      (Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N ≤ 1.001 * N / Real.log N := by
  have h : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (nhds 1) := by
    apply (isEquivalent_iff_tendsto_one _).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h₁ := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := h₁.comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have h₃ := tendsto_const_nhds (x := Real.log 2) |>.div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₄ := (h₂.mul ((tendsto_const_nhds (x := (2:ℝ))).div (h₃.add_const 1) (by norm_num))).sub h₁
  norm_num [Function.comp_def] at h₄
  filter_upwards [h₄.eventually (Icc_mem_nhds (by norm_num : (0.999:ℝ)<1) (by norm_num : (1:ℝ)<1.001)),
      eventually_ge_atTop 2] with N hm hn
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hp := Real.log_pos hN
  have hh : 0 < Real.log (2*N) := Real.log_pos (by linarith)
  have he := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)
  have eq : (Nat.primeCounting (2*N) : ℝ) / (2*N / Real.log (2*N)) *
      (2 / (Real.log 2 / Real.log N + 1)) - (Nat.primeCounting N : ℝ) / (N / Real.log N) =
      ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / (N / Real.log N) := by
    rw [he] at hh ⊢
    have pos : 0 < Real.log 2 / Real.log N + 1 := by positivity
    field_simp
  rw [eq] at hm
  simp only [mul_div_assoc]
  exact ⟨(le_div_iff₀ (by positivity)).mp hm.1, (div_le_iff₀ (by positivity)).mp hm.2⟩
#print axioms dyadic_pnt
end Gaps
