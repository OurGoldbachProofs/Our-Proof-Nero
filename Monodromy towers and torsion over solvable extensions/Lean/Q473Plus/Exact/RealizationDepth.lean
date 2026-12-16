import Q473Plus.Exact.Words

namespace Q473Plus.Exact.Words

/-- Least nonnegative exponent with weight at least an+s at (i,j). -/
def entryDepth (a n s i j : ℕ) : ℕ :=
  a + if s + i ≤ j then 0 else if s + i ≤ j + n then 1 else 2

theorem entry_min {n s i j : ℕ} (hi : i < n) (hj : j < n) (hs : s ≤ n) (a b : ℕ) :
    entryDepth a n s i j ≤ b ↔ a * n + s + i ≤ b * n + j := by
  have h0 : a ≤ b → a * n ≤ b * n := fun h => Nat.mul_le_mul_right n h
  have h1 (h : a + 1 ≤ b) : a * n + n ≤ b * n := by
    simpa only [add_mul, one_mul] using Nat.mul_le_mul_right n h
  have h2 (h : a + 2 ≤ b) : a * n + 2 * n ≤ b * n := by
    simpa only [add_mul] using Nat.mul_le_mul_right n h
  have r0 : b ≤ a → b * n ≤ a * n := fun h => Nat.mul_le_mul_right n h
  have r1 (h : b + 1 ≤ a) : b * n + n ≤ a * n := by
    simpa only [add_mul, one_mul] using Nat.mul_le_mul_right n h
  have r2 (h : b ≤ a + 1) : b * n ≤ a * n + n := by
    simpa only [add_mul, one_mul] using Nat.mul_le_mul_right n h
  unfold entryDepth
  split_ifs <;> omega

theorem last_column {n s i : ℕ} (hi : i < n) (hs : s ≤ n) (a : ℕ) :
    entryDepth a n s i (n - 1) = rowDepth a n s i := by
  unfold entryDepth rowDepth
  split_ifs <;> omega

theorem first_row {n s j : ℕ} (hj : j < n) (hs : s ≤ n) (a : ℕ) :
    entryDepth a n s 0 j = colDepth a s j := by
  unfold entryDepth colDepth
  split_ifs <;> omega

theorem diagonal_depth {n s : ℕ} (hs : 0 < s) (hlt : s ≤ n) (a i : ℕ) :
    entryDepth a n s i i = a + 1 := by
  unfold entryDepth
  split_ifs <;> omega

theorem row_le_entry {n s i j : ℕ} (hi : i < n) (hj : j < n) (hs : s ≤ n) (a : ℕ) :
    rowDepth a n s i ≤ entryDepth a n s i j := by
  unfold rowDepth entryDepth
  split_ifs <;> omega

def leading (R : Type*) [Zero R] [One R] (a n s i j : ℕ) : R :=
  if entryDepth a n s i j = rowDepth a n s i then 1 else 0

theorem first_leading (R : Type*) [Zero R] [One R] {n s : ℕ}
    (hs : s < n) (a j : ℕ) :
    leading R a n s 0 j = if s ≤ j then 1 else 0 := by
  unfold leading entryDepth rowDepth
  split_ifs <;> first | rfl | omega

theorem scaled_leading {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (p : R) (hp : f p = 0) (a n s i j : ℕ)
    (hi : i < n) (hj : j < n) (hs : s ≤ n) (x : R) :
    ∃ z : R, p ^ entryDepth a n s i j * x = p ^ rowDepth a n s i * z ∧
      f z = leading K a n s i j * f x := by
  have le := row_le_entry hi hj hs a
  unfold leading
  split
  · rename_i h
    exact ⟨x, by rw [h], by simp⟩
  · rename_i h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
    have hn : d ≠ 0 := by omega
    exact ⟨p ^ d * x, by rw [hd, pow_add, mul_assoc], by simp [hp, hn]⟩

end Q473Plus.Exact.Words
