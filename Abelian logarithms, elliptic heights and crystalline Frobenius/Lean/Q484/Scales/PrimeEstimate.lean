import Mathlib

open Filter

namespace Q484.Scales

private theorem eventually_pow_twenty :
    ∀ᶠ n : ℕ in atTop, n ^ 20 ≤ 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 20 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  change (n : ℝ) ^ 20 / 2 ^ n < 1 at hn
  have he := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  exact_mod_cast he.le

private theorem prime_estimate_aux (x k n : ℕ) (hn : 4 ≤ n)
    (hlo : n * n ≤ 2 * x) (hhi : 2 * x < (n + 1) * (n + 1))
    (hk : k ^ 2 ≤ x) (he : (n + 1) ^ 20 ≤ 2 ^ (n + 1)) :
    x * ((2*x) ^ n * 4 ^ (2*x/3) * (2*x)^k) ≤ 4^x := by
  have hkn : k ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have hbase : (2*x)^10 ≤ 2^(n+1) := by
    apply le_trans (Nat.pow_le_pow_left hhi.le 10)
    rw [← sq, ← pow_mul]
    exact he
  have hexp : (n+1)*(1+n+k) + 2*(2*x/3)*10 ≤ 2*x*10 := by
    have hb : (n+1)*(1+n+k) ≤ 3*(n*n) := by
      nlinarith [Nat.mul_le_mul_left (n+1) hkn,
        Nat.mul_le_mul_left n hn]
    omega
  suffices h : ((2*x)^(1+n+k) * 4^(2*x/3))^10 ≤ (4^x)^10 by
    have hh : (2*x)^(1+n+k) * 4^(2*x/3) ≤ 4^x := by
      by_contra! hlt
      exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hlt (by decide))
    refine le_trans ?_ hh
    rw [pow_add, pow_add, pow_one]
    calc
      _ ≤ (2*x) * ((2*x) ^ n * 4 ^ (2*x/3) * (2*x)^k) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  calc
    _ = ((2*x)^10)^(1+n+k) * (2^(2*(2*x/3)*10)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (1+n+k) 10,
        pow_mul (2*x) 10 (1+n+k), pow_mul 2 (2*(2*x/3)) 10,
        pow_mul 2 2 (2*x/3)]
      <;> rfl
    _ ≤ (2^(n+1))^(1+n+k) * (2^(2*(2*x/3)*10)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
    _ = 2^((n+1)*(1+n+k) + 2*(2*x/3)*10) := by rw [← pow_mul, pow_add]
    _ ≤ 2^(2*x*10) := Nat.pow_le_pow_right (by decide) hexp
    _ = (4^x)^10 := by rw [pow_mul, pow_mul] <;> rfl

theorem eventually_prime_estimate :
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ, k^2 ≤ x →
      x * ((2*x) ^ Nat.sqrt (2*x) * 4 ^ (2*x/3) * (2*x)^k) ≤ 4^x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_pow_twenty
  filter_upwards [eventually_ge_atTop ((N+4)*(N+4))] with x hx k hk
  have hhi := Nat.lt_succ_sqrt (2*x)
  have hn : N + 4 ≤ Nat.sqrt (2*x) := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  exact prime_estimate_aux x k (Nat.sqrt (2*x)) (by omega)
    (Nat.sqrt_le _) hhi hk (hN _ (by omega))

end Q484.Scales
