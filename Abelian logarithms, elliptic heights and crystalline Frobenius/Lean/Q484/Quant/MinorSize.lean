import Mathlib

open Filter Topology Asymptotics
namespace Q484.Quant

private theorem minor_nat_bound (D M b n m : ℕ) (h : n + m = D) :
    D * (2^b * (D * (M * (n.factorial * (2^b)^n * m)))) ≤
      2 ^ (D * D * M * D.factorial * D + b * (D + 1)) := by
  have hn : n ≤ D := by omega
  have hm : m ≤ D := by omega
  rw [pow_add, pow_mul 2 b (D + 1)]
  calc
    _ = (D * D * M * n.factorial * m) * (2^b)^(n+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul
      ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.factorial_le hn)) hm).trans
        Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ hn))

theorem minor_size (D M : ℕ) (y : ℕ → ℝ) (bits : ℕ → ℕ)
    (hy : Tendsto y atTop atTop)
    (hb : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ d : ℕ, 2 * (d : ℝ) ≤ Real.log 2 / 40 * y i / Real.log (y i) ∧
      ∀ n m : ℕ, n + m = D →
        D * (2^bits i * (D * (M * (n.factorial * (2^bits i)^n * m)))) ≤ 2^d := by
  let c := D * D * M * D.factorial * D
  have hl : Tendsto (fun i => Real.log (y i) / y i) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hy)
  have hlim : Tendsto (fun i => 2 * (((c + bits i * (D + 1) : ℕ) : ℝ)) *
      Real.log (y i) / y i) atTop (𝓝 0) := by
    have h := ((hl.const_mul (c : ℝ)).add (hb.mul_const ((D : ℝ) + 1))).const_mul 2
    simp only [mul_zero, zero_mul, add_zero] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    push_cast
    ring
  filter_upwards [hy.eventually (eventually_gt_atTop (1 : ℝ)),
    hlim.eventually (gt_mem_nhds (show 0 < Real.log 2 / 40 from
      div_pos (Real.log_pos (by norm_num)) (by norm_num)))] with i hi hbnd
  refine ⟨c + bits i * (D + 1), ?_, minor_nat_bound D M (bits i)⟩
  rw [le_div_iff₀ (Real.log_pos hi)]
  exact (div_le_iff₀ (zero_lt_one.trans hi)).mp (le_of_lt hbnd)

end Q484.Quant
