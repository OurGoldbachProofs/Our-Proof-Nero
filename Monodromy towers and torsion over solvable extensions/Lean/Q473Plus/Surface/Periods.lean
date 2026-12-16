import Mathlib

namespace Q473Plus.Surface

theorem power_mod_mersenne {q : ℕ} (hq : 2 ≤ q) (h : ℕ) :
    2 ^ h % (2 ^ q - 1) = 2 ^ (h % q) := by
  have hd : 4 ≤ (2 : ℕ)^q := Nat.pow_le_pow_right (show 0 < 2 by decide) hq
  have hbase : 2 ^ q ≡ 1 [MOD 2 ^ q - 1] := by
    symm
    rw [Nat.modEq_iff_dvd' (by omega)]
  have hmod : 2 ^ h ≡ 2 ^ (h % q) [MOD 2 ^ q - 1] := by
    calc
      2 ^ h = 2 ^ (h % q) * (2 ^ q) ^ (h / q) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (h % q) * 1 ^ (h / q) [MOD 2 ^ q - 1] :=
        (Nat.ModEq.refl _).mul (hbase.pow _)
      _ = 2 ^ (h % q) := by simp
  have hs : 2 ^ (h % q) < 2 ^ q - 1 := by
    have hh : h % q + 1 ≤ q := Nat.mod_lt _ (by omega)
    have he := Nat.pow_le_pow_right (show 0 < 2 by decide) hh
    rw [pow_succ] at he
    omega
  exact Eq.trans hmod (Nat.mod_eq_of_lt hs)

theorem mersenne_iff {q : ℕ} (hq : 2 ≤ q) (a h : ℕ) :
    2 ^ h ≡ 2 ^ a [MOD 2 ^ q - 1] ↔ h ≡ a [MOD q] := by
  unfold Nat.ModEq
  rw [power_mod_mersenne hq, power_mod_mersenne hq]
  exact (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective.eq_iff

theorem surface_length (r N L t : ℕ) (hr : 2 * L ≤ r) (hN : 1 ≤ N) :
    4 * r * N + (L + 1) + min (2 * L) (L + 1 + t) - 4 * (2 * L) =
      4 * r * N - 7 * L + 1 + min (2 * L) (L + 1 + t) := by
  have := Nat.mul_le_mul_left (4 * r) hN
  omega

theorem sextic_length {q : ℕ} (hq : 2 ≤ q) (a h L r : ℕ) (hr : 2 * L ≤ r) :
    4 * r * 2 ^ h + L + (if 2 ^ h ≡ 2 ^ a [MOD 2 ^ q - 1] then 2 * L else L)
      - 4 * (2 * L) =
    4 * r * 2 ^ h - 6 * L + (if h ≡ a [MOD q] then L else 0) := by
  have := Nat.mul_le_mul_left (4 * r) (Nat.succ_le_of_lt (show 0 < (2 : ℕ) ^ h by positivity))
  simp only [mersenne_iff hq]
  split <;> omega

end Q473Plus.Surface
