import Mathlib

namespace Q484.Scales

theorem product_bounds {P : Finset ℕ} {y : ℕ}
    (h : ∀ p ∈ P, y ≤ p ∧ p ≤ 2 * y) :
    y ^ P.card ≤ (∏ p ∈ P, p) ∧ (∏ p ∈ P, p) ≤ (2 * y) ^ P.card := by
  constructor
  · calc
      y ^ P.card = ∏ _p ∈ P, y := by simp
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp => (h p hp).1
  · calc
      (∏ p ∈ P, p) ≤ ∏ _p ∈ P, 2 * y := Finset.prod_le_prod fun p hp => (h p hp).2
      _ = (2 * y) ^ P.card := by simp

theorem pow_le_product {P : Finset ℕ} {y t : ℕ} (hy : 1 ≤ y)
    (h : ∀ p ∈ P, y ≤ p ∧ p ≤ 2 * y) (ht : t ≤ P.card) :
    y ^ t ≤ ∏ p ∈ P, p :=
  (Nat.pow_le_pow_right hy ht).trans (product_bounds h).1

private theorem twice_le_pow {y : ℕ} (hy : 4 ≤ y) : 2 * y ≤ 2 ^ (y - 1) := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    rw [show y + 1 - 1 = y - 1 + 1 by omega, pow_succ]
    omega

theorem product_lt_two_pow_sq {P : Finset ℕ} {y : ℕ} (hy : 4 ≤ y)
    (h : ∀ p ∈ P, y ≤ p ∧ p ≤ 2 * y) :
    (∏ p ∈ P, p) < 2 ^ (y ^ 2) := by
  have hc : P.card ≤ y + 1 := by
    have incl : P ⊆ Finset.Icc y (2 * y) := fun p hp => Finset.mem_Icc.mpr (h p hp)
    have bound := Finset.card_le_card incl
    rw [Nat.card_Icc] at bound
    omega
  calc
    (∏ p ∈ P, p) ≤ (2 * y) ^ P.card := (product_bounds h).2
    _ ≤ (2 * y) ^ (y + 1) := Nat.pow_le_pow_right (by omega) hc
    _ ≤ (2 ^ (y - 1)) ^ (y + 1) := Nat.pow_le_pow_left (twice_le_pow hy) _
    _ = 2 ^ ((y - 1) * (y + 1)) := (pow_mul _ _ _).symm
    _ < 2 ^ (y ^ 2) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      have he : y - 1 + 1 = y := by omega
      nlinarith [congrArg (fun n : ℕ => n * (y + 1)) he]

theorem eventually_product_lt_two_pow_sq :
    ∀ᶠ y : ℕ in Filter.atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, y ≤ p ∧ p ≤ 2 * y) → (∏ p ∈ P, p) < 2 ^ (y ^ 2) := by
  filter_upwards [Filter.eventually_ge_atTop 4] with y hy P h
  exact product_lt_two_pow_sq hy h

end Q484.Scales
