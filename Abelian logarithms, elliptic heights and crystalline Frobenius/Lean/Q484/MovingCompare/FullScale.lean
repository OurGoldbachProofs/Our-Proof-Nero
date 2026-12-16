import Q484.Scales.Paper
namespace Q484.MovingCompare
open Q484.Scales Filter Real
set_option maxHeartbeats 1000000

theorem full_scale {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop,
    let L := ⌈(X (m i))^3⌉₊
    0 < L^k ∧ L^k ≤ auxU k (m i) ∧ X (m i) ≤ (L:ℝ) ∧ 1 ≤ log (smoothR (m i)) := by
  have hx : Tendsto X atTop atTop := by
    have h : Tendsto (fun j : ℕ => log (j:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [tendsto_atTop.1 h (a * log 2)] with j hj
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hj
  filter_upwards [(hx.comp scale.m_top).eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp (smooth_top.comp scale.m_top)).eventually (eventually_ge_atTop 1)]
    with i hX hr
  intro L
  change 2 ≤ X (m i) at hX
  have h₁ : 1 ≤ X (m i) := by linarith
  have h₂ : X (m i) ≤ (X (m i))^3 := by
    simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 3 by decide)
  have hL : X (m i) ≤ (L:ℝ) := h₂.trans (Nat.le_ceil _)
  have hp : 0 < L := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : 0 < X (m i)) hL)
  refine ⟨pow_pos hp _, ?_,hL,hr⟩
  have hc : (L:ℝ) ≤ (X (m i))^10 := by
    have h₃ : (L:ℝ) < (X (m i))^3+1 := Nat.ceil_lt_add_one (by linarith)
    have h₄ := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ (X (m i))^3)
    refine le_trans ?_ (pow_le_pow_right₀ h₁ (show 4 ≤ 10 by decide))
    rw [pow_succ]
    linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hc k).trans ?_
  rw [← pow_mul]
  exact Nat.le_ceil _

theorem passive_full {L k d H : ℕ} {C x R : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hx : x ≤ L) (hr : 1 ≤ log R)
    (h : log d + log H ≤ C * ((L:ℝ)^(k-1)*x + (L:ℝ)^k*log R)) :
    log d + log H ≤ (2*C) * ((L^k:ℕ):ℝ) * log R := by
  rw [Nat.cast_pow]
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (L:ℝ)^(k-1))
  rw [← pow_succ, Nat.sub_add_cancel hk] at h₁
  have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ (L:ℝ)^k) hr
  linarith [mul_le_mul_of_nonneg_left (h₁.trans h₂) hC]

end Q484.MovingCompare
