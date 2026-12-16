import Q484.Main.StopSpace

namespace Q484.Main

theorem stage_exponents (d N : ℕ) (hd : d ≤ N) (hn : 4 ≤ N) :
    N + (N+1)*d + N^5 ≤ N^10 := by
  have h1 : N + (N+1)*d ≤ N + (N+1)*N :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
  have h2 : N + (N+1)*N ≤ N^3 := by
    nlinarith [Nat.mul_le_mul_right (N^2) hn]
  have h3 : N^3 ≤ N^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 2*N^5 ≤ N^6 := by
    rw [pow_succ N 5, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h5 : N^6 ≤ N^10 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem stage_budget (d R N : ℕ) (hd : d ≤ N) (hn : 4 ≤ N)
    (hc : d*d.factorial ≤ 2^N) (hr : R ≤ 2^N) :
    (d:ℝ) * ((d.factorial:ℝ) * ((R:ℝ)+1)^d * ((2:ℝ)^(N^10))⁻¹) ≤
      ((2:ℝ)^(N^5))⁻¹ := by
  have hfac : (d:ℝ) * (d.factorial:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hc
  have hra : (R:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hr
  have hbase : (R:ℝ)+1 ≤ (2:ℝ)^(N+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := N)]
  rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, ← one_div ((2:ℝ)^(N^5)),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2:ℝ)^N * ((2:ℝ)^(N+1))^d * (2:ℝ)^(N^5) := by gcongr
    _ = (2:ℝ)^(N+(N+1)*d+N^5) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (stage_exponents d N hd hn)

end Q484.Main

