import Mathlib

namespace Q484.Scales

open Nat Finset

theorem log_prime_product_bounds {P : Finset ℕ} {y : ℕ} (hy : 2 ≤ y)
    (h : ∀ p ∈ P, y ≤ p ∧ p ≤ 2 * y) (hp : ∀ p ∈ P, p.Prime) :
    (P.card : ℝ) * Real.log y ≤ Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ∧
    Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ 2 * (y : ℝ) * Real.log 4 := by
  have hl : y ^ P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p ha => (h p ha).1
  have hu : (∏ p ∈ P, p) ≤ 4 ^ (2 * y) := by
    apply le_trans _ (primorial_le_four_pow (2 * y))
    have hs : P ⊆ (range (2*y+1)).filter Nat.Prime := by
      intro p ha
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p ha).2), hp p ha⟩
    exact Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p ha _ => (mem_filter.mp ha).2.one_lt.le)
  have hpos : 0 < y ^ P.card := pow_pos (by omega) _
  have hlo := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hl)
  have hup := Real.log_le_log (Nat.cast_pos.mpr (hpos.trans_le hl)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, Real.log_pow] at hlo
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul] at hup
  norm_num only [Nat.cast_ofNat] at hup
  exact ⟨hlo, hup⟩

end Q484.Scales
