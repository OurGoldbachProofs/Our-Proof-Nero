import Mathlib

namespace Q473Plus.Exact.Words

/-- Value of the q successive digits starting at h, most significant first. -/
def block (w : ℕ → ℕ) (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => 2 ^ q * w h + block w (h + 1) q

theorem block_lt {w : ℕ → ℕ} (bits : ∀ i, w i ≤ 1) (h q : ℕ) :
    block w h q < 2 ^ q := by
  induction q generalizing h with
  | zero => simp [block]
  | succ q ih =>
    rw [block, pow_succ]
    have hmul := Nat.mul_le_mul_left (2 ^ q) (bits h)
    have := ih (h + 1)
    omega

theorem append_digit (w : ℕ → ℕ) (h q : ℕ) :
    block w h (q + 1) = 2 * block w h q + w (h + q) := by
  induction q generalizing h with
  | zero => simp [block]
  | succ q ih =>
    rw [block, ih (h + 1), block, pow_succ,
      show h + 1 + q = h + (q + 1) by omega]
    ring

theorem rotate {w : ℕ → ℕ} {q : ℕ} (period : ∀ i, w (i + q) = w i) (h : ℕ) :
    2 * block w h q = (2 ^ q - 1) * w h + block w (h + 1) q := by
  have e := append_digit w h q
  rw [block, period] at e
  have hp : 0 < 2 ^ q := by positivity
  have hm := Nat.mul_le_mul_right (w h) (show 1 ≤ 2 ^ q by omega)
  rw [Nat.sub_mul, one_mul]
  omega

/-- One step of long division. Oddness rules out the ambiguous midpoint. -/
theorem step {s n D b c : ℕ} (odd : Odd n) (hs : 0 < s) (hlt : s < n)
    (hd : 0 < D) (hc : c ≤ D) (hb : b ≤ 1)
    (eq : D * (2 * s) = D * (n * b) + c * n) :
    0 < (2 * s) % n ∧ c * n = D * ((2 * s) % n) ∧
      b = (if s ≤ (n + 1) / 2 - 1 then 0 else 1) := by
  obtain ⟨k, hk⟩ := odd
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [mul_zero, zero_add] at eq
    have le : 2 * s ≤ n := Nat.le_of_mul_le_mul_left
      (eq.trans_le (Nat.mul_le_mul_right n hc)) hd
    rw [Nat.mod_eq_of_lt (show 2 * s < n by omega), ite_eq_left (by omega)]
    exact ⟨by omega, eq.symm, rfl⟩
  · simp only [mul_one] at eq
    have le : n ≤ 2 * s := Nat.le_of_mul_le_mul_left (by omega : D * n ≤ D * (2 * s)) hd
    rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (show 2 * s - n < n by omega),
      Nat.mul_sub, ite_eq_right (by omega)]
    exact ⟨by omega, by omega, rfl⟩

/-- The rational equality is in cross-multiplied form. No real expansion is needed. -/
theorem orbit {w : ℕ → ℕ} {q r n u : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q) (odd : Odd n)
    (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ) :
    0 < (r * 2 ^ h) % n ∧
    block w h q * n = (2 ^ q - 1) * ((r * 2 ^ h) % n) ∧
    w h = (if (r * 2 ^ h) % n ≤ (n + 1) / 2 - 1 then 0 else 1) := by
  have hd : 0 < 2 ^ q - 1 := by
    have hpow : 1 < (2 : ℕ) ^ q := one_lt_pow₀ (by decide) hq.ne'
    omega
  have advance (i : ℕ) (hs : 0 < (r * 2 ^ i) % n)
      (he : block w i q * n = (2 ^ q - 1) * ((r * 2 ^ i) % n)) :
      0 < (r * 2 ^ (i + 1)) % n ∧
      block w (i + 1) q * n = (2 ^ q - 1) * ((r * 2 ^ (i + 1)) % n) ∧
      w i = (if (r * 2 ^ i) % n ≤ (n + 1) / 2 - 1 then 0 else 1) := by
    have hm : (r * 2 ^ (i + 1)) % n = (2 * ((r * 2 ^ i) % n)) % n := by
      rw [pow_succ, ← mul_assoc, mul_comm (r * 2 ^ i), Nat.mul_mod_mod]
    rw [hm]
    apply step odd hs (Nat.mod_lt _ (by omega)) hd
      (show block w (i + 1) q ≤ 2 ^ q - 1 by have := block_lt bits (i + 1) q; omega) (bits i)
    calc
      _ = 2 * ((2 ^ q - 1) * ((r * 2 ^ i) % n)) := by ring
      _ = (2 * block w i q) * n := by rw [← he]; ring
      _ = _ := by rw [rotate period]; ring
  have aux (i : ℕ) : 0 < (r * 2 ^ i) % n ∧
      block w i q * n = (2 ^ q - 1) * ((r * 2 ^ i) % n) := by
    induction i with
    | zero => simpa only [pow_zero, mul_one, hr] using And.intro hu frac
    | succ i ih =>
      have e := advance i ih.1 ih.2
      exact ⟨e.1, e.2.1⟩
  exact ⟨(aux h).1, (aux h).2, (advance h (aux h).1 (aux h).2).2.2⟩

open Finset

/-- The zero-based row and column minima on the standard and dual blocks. -/
def rowDepth (a n s i : ℕ) : ℕ := a + if i < n - s then 0 else 1
def colDepth (a s i : ℕ) : ℕ := a + if i < s then 1 else 0

theorem row_min {n s i : ℕ} (hi : i < n) (hs : s ≤ n) (a b : ℕ) :
    rowDepth a n s i ≤ b ↔ a * n + s + i + 1 ≤ b * n + n := by
  unfold rowDepth
  split <;> constructor
  · intro h
    have := Nat.mul_le_mul_right n (show a ≤ b by omega)
    omega
  · intro h
    by_contra! he
    have hm := Nat.mul_le_mul_right n (show b + 1 ≤ a by omega)
    rw [add_mul, one_mul] at hm
    omega
  · intro h
    have hm := Nat.mul_le_mul_right n h
    rw [add_mul, one_mul] at hm
    omega
  · intro h
    by_contra! he
    have := Nat.mul_le_mul_right n (show b ≤ a by omega)
    omega

theorem col_min {n s i : ℕ} (hi : i < n) (hs : s ≤ n) (a b : ℕ) :
    colDepth a s i ≤ b ↔ a * n + s ≤ b * n + i := by
  unfold colDepth
  split <;> constructor
  · intro h
    have hm := Nat.mul_le_mul_right n h
    rw [add_mul, one_mul] at hm
    omega
  · intro h
    by_contra! he
    have := Nat.mul_le_mul_right n (show b ≤ a by omega)
    omega
  · intro h
    have := Nat.mul_le_mul_right n (show a ≤ b by omega)
    omega
  · intro h
    by_contra! he
    have hm := Nat.mul_le_mul_right n (show b + 1 ≤ a by omega)
    rw [add_mul, one_mul] at hm
    omega

theorem row_sum {s n : ℕ} (hs : s ≤ n) (a : ℕ) :
    ∑ i ∈ range n, rowDepth a n s i = a * n + s := by
  calc
    _ = ∑ i ∈ range (n - s + s), rowDepth a n s i := by rw [Nat.sub_add_cancel hs]
    _ = (∑ _i ∈ range (n - s), a) + ∑ _i ∈ range s, (a + 1) := by
      rw [sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [rowDepth, mem_range.mp hi]
      · apply sum_congr rfl
        intro i _
        simp [rowDepth, Nat.not_lt.mpr (Nat.le_add_right (n - s) i)]
    _ = _ := by
      simp only [sum_const, card_range, smul_eq_mul]
      rw [Nat.sub_mul, mul_add, mul_one, mul_comm a n]
      have := Nat.mul_le_mul_right a hs
      omega

theorem col_sum {s n : ℕ} (hs : s ≤ n) (a : ℕ) :
    ∑ i ∈ range n, colDepth a s i = a * n + s := by
  calc
    _ = ∑ i ∈ range (s + (n - s)), colDepth a s i := by rw [Nat.add_sub_of_le hs]
    _ = (∑ _i ∈ range s, (a + 1)) + ∑ _i ∈ range (n - s), a := by
      rw [sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [colDepth, mem_range.mp hi]
      · apply sum_congr rfl
        intro i _
        simp [colDepth, Nat.not_lt.mpr (Nat.le_add_right s i)]
    _ = _ := by
      simp only [sum_const, card_range, smul_eq_mul]
      rw [Nat.sub_mul, mul_add, mul_one, mul_comm a n]
      have := Nat.mul_le_mul_right a hs
      omega

/-- A reduced strictly fractional repeating word has odd denominator at least three. -/
theorem denominator {w : ℕ → ℕ} {q u n : ℕ} (hq : 0 < q)
    (hu : 0 < u) (hun : u < n) (cop : Nat.Coprime u n)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) :
    Odd n ∧ 3 ≤ n := by
  have dvd : n ∣ 2 ^ q - 1 := cop.symm.dvd_of_dvd_mul_right
    (by rw [← frac]; exact dvd_mul_left _ _)
  obtain ⟨k, hk⟩ := dvd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [pow_succ] at hk
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have hn : n % 2 = 1 := by
    by_contra h
    have he : n = n / 2 * 2 := by omega
    conv_rhs at hk => rw [he, mul_right_comm]
    omega
  exact ⟨⟨n / 2, by omega⟩, by omega⟩

theorem depth_coprime {r n u : ℕ} (odd : Odd n) (cop : Nat.Coprime u n)
    (hr : r % n = u) (h : ℕ) : Nat.Coprime (r * 2 ^ h) n := by
  have hc : Nat.Coprime r n := by
    show Nat.gcd r n = 1
    rw [Nat.gcd_comm, Nat.gcd_rec n r, hr]
    exact cop
  have ht : Nat.Coprime 2 n := by
    obtain ⟨k, hk⟩ := odd
    show Nat.gcd 2 n = 1
    rw [Nat.gcd_rec 2 n, show n % 2 = 1 by omega]
    decide
  exact hc.mul_left (ht.pow_left h)

end Q473Plus.Exact.Words
