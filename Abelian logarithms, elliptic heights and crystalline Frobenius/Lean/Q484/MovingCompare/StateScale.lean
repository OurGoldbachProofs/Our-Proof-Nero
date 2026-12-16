import Q484.Scales.Paper

namespace Q484.MovingCompare
open Q484.Scales Filter Real

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem state_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop,
      let L := ⌈(X (m n))^3⌉₊
      ∀ H : ℕ, 0 < H → log (H : ℝ) ≤ C*(L : ℝ)^(k-1)*X (m n) →
        H*((m n)^k)^(b*L^k) ≤ 2^(auxU k (m n)/2) := by
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun i : ℕ => log (i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    (ht.comp h.m_top).eventually (eventually_ge_atTop (2*log 2)),
    (ht.comp h.m_top).eventually
      (eventually_ge_atTop (3 * (C + (k : ℝ)*b*log 2))),
    ((U_top (by omega : 0 < k)).comp h.m_top).eventually (eventually_ge_atTop 2)]
    with n hm hx hc hu
  intro L H hH hlog
  have hx2 : 2 ≤ X (m n) := (le_div_iff₀ h₂).mpr hx
  have hx1 : 1 ≤ X (m n) := by linarith
  have hx0 : 0 ≤ X (m n) := zero_le_one.trans hx1
  have he : log (m n : ℝ) = X (m n)*log 2 := (div_mul_cancel₀ _ h₂.ne').symm
  change 3 * (C + (k : ℝ)*b*log 2) ≤ log (m n : ℝ) at hc
  rw [he] at hc
  have hl : (L : ℝ) ≤ X (m n)^4 := by
    have hceil := Nat.ceil_lt_add_one (pow_nonneg hx0 3)
    unfold L
    linarith only [hceil, one_le_pow₀ hx1 (n := 3),
      mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx0 3)]
  have hp : (L : ℝ)^k ≤ X (m n)^(4*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl _
  have hp' : (L : ℝ)^(k-1) ≤ X (m n)^(4*k) := by
    have hL : 1 ≤ (L : ℝ) := (one_le_pow₀ hx1 (n := 3)).trans (Nat.le_ceil _)
    exact (pow_le_pow_right₀ hL (Nat.sub_le _ _)).trans hp
  have hu' : (auxU k (m n) : ℝ) ≤ 3 * ((auxU k (m n)/2 : ℕ) : ℝ) := by
    change 2 ≤ auxU k (m n) at hu
    exact_mod_cast (show auxU k (m n) ≤ 3 * (auxU k (m n)/2) by omega)
  have hp'' : X (m n)^(4*k) * X (m n) * X (m n) ≤
      3 * ((auxU k (m n)/2 : ℕ) : ℝ) := by
    rw [← pow_succ, ← pow_succ]
    exact (pow_le_pow_right₀ hx1 (show 4*k+1+1 ≤ 10*k by omega)).trans
      ((Nat.le_ceil _).trans hu')
  have hb : log ((H : ℝ) * ((m n : ℝ)^k)^(b*L^k)) ≤
      log ((2 : ℝ)^(auxU k (m n)/2)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Nat.cast_mul, Nat.cast_pow, he]
    linarith only [hlog,
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ C*X (m n) by positivity),
      mul_le_mul_of_nonneg_right hp
        (show 0 ≤ (b : ℝ)*k*X (m n)*log 2 by positivity),
      mul_le_mul_of_nonneg_right hc
        (show 0 ≤ X (m n)^(4*k)*X (m n) by positivity),
      mul_le_mul_of_nonneg_right hp'' h₂.le]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hb

end Q484.MovingCompare
