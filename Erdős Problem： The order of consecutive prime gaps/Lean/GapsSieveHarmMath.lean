import GapsSieveHarmBase
open Finset Filter
namespace Gaps.Sieve

theorem smooth_large {N d : ℕ} {s δ : ℝ} (hN : 1 < N)
    (hd : d ≤ ⌊(N:ℝ)^s⌋₊) (m : ℕ) (hm : ⌊(N:ℝ)^(s+δ)⌋₊ < d*m) :
    δ * Real.log N ≤ Real.log m := by
  have hp : 0 < (N:ℝ) := by positivity
  have lt : (N:ℝ)^(s+δ) < (d:ℝ)*m := by
    rw [← Nat.cast_mul]
    exact Nat.lt_of_floor_lt hm
  rw [Real.rpow_add hp] at lt
  have ht := lt.trans_le (mul_le_mul_of_nonneg_right
    ((Nat.le_floor_iff (Real.rpow_nonneg hp.le _)).mp hd) (Nat.cast_nonneg m))
  have h := Real.log_le_log (Real.rpow_pos_of_pos hp δ)
    (le_of_mul_le_mul_left ht.le (Real.rpow_pos_of_pos hp s))
  rwa [Real.log_rpow hp] at h

theorem scaled_mass {W X : ℕ} :
    (∑ d ∈ support W X, (d:ℝ)⁻¹ * (((d*W:ℕ):ℝ) / (d*W).totient)) =
    ((W:ℝ)/W.totient) * mass W X := by
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp h1).1
  rw [Nat.totient_mul h2.2, Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn]
  ring
end Gaps.Sieve
