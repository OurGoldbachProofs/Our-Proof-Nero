import Mathlib

open Filter

namespace Q484.Scales

private theorem eventually_pow_degree (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  change (n : ℝ) ^ d / 2 ^ n < 1 at hn
  have he := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  exact_mod_cast he.le

private theorem prime_log_aux (y k n : ℕ) (hn : 4 ≤ n)
    (hlo : n * n ≤ 2 * y) (hhi : 2 * y < (n + 1) * (n + 1))
    (hk : (2*y)^(10*k) ≤ 2^y) (he : (n + 1) ^ 200 ≤ 2 ^ (n + 1)) :
    y * ((2*y) ^ n * 4 ^ (2*y/3) * (2*y)^k) ≤ 4^y := by
  have hbase : (2*y)^100 ≤ 2^(n+1) := by
    apply le_trans (Nat.pow_le_pow_left hhi.le 100)
    rw [← sq, ← pow_mul]
    exact he
  have hk' : ((2*y)^k)^100 ≤ 2^(y*10) := by
    rw [← pow_mul, show k*100 = 10*k*10 by ring, pow_mul (2*y) (10*k) 10, pow_mul 2 y 10]
    exact Nat.pow_le_pow_left hk _
  have hexp : (n+1)*(1+n) + y*10 + 2*(2*y/3)*100 ≤ 2*y*100 := by
    have hb : (n+1)*(1+n) ≤ 2*(n*n) := by
      nlinarith [Nat.mul_le_mul_left n hn]
    omega
  suffices h : ((2*y)^(1+n) * (2*y)^k * 4^(2*y/3))^100 ≤ (4^y)^100 by
    have hh : (2*y)^(1+n) * (2*y)^k * 4^(2*y/3) ≤ 4^y := by
      by_contra! hlt
      exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hlt (by decide))
    refine le_trans ?_ hh
    rw [pow_add, pow_one]
    calc
      _ ≤ (2*y) * ((2*y) ^ n * 4 ^ (2*y/3) * (2*y)^k) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  calc
    _ = ((2*y)^100)^(1+n) * ((2*y)^k)^100 * (2^(2*(2*y/3)*100)) := by
      rw [mul_pow, mul_pow ((2*y)^(1+n)) ((2*y)^k), ← pow_mul (2*y) (1+n) 100,
        Nat.mul_comm (1+n) 100, pow_mul (2*y) 100 (1+n),
        pow_mul 2 (2*(2*y/3)) 100, pow_mul 2 2 (2*y/3)]
      rfl
    _ ≤ (2^(n+1))^(1+n) * 2^(y*10) * (2^(2*(2*y/3)*100)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hk')
    _ = 2^((n+1)*(1+n) + y*10 + 2*(2*y/3)*100) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(2*y*100) := Nat.pow_le_pow_right (by decide) hexp
    _ = (4^y)^100 := by rw [pow_mul, pow_mul]; rfl

theorem eventually_prime_log :
    ∀ᶠ y : ℕ in atTop, ∀ k : ℕ, (2*y)^(10*k) ≤ 2^y →
      y * ((2*y) ^ Nat.sqrt (2*y) * 4 ^ (2*y/3) * (2*y)^k) ≤ 4^y := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_pow_degree 200)
  filter_upwards [eventually_ge_atTop ((N+4)*(N+4))] with y hy k hk
  have hhi := Nat.lt_succ_sqrt (2*y)
  have hn : N + 4 ≤ Nat.sqrt (2*y) := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  exact prime_log_aux y k (Nat.sqrt (2*y)) (by omega)
    (Nat.sqrt_le _) hhi hk (hN _ (by omega))

end Q484.Scales
