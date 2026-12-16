import Mathlib

namespace Q484.Crystal
open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} (h : DividedPowers I)
  {δ : R} (hd : δ ∈ I)

include h hd

theorem pd_power (n : ℕ) : δ ^ n = (n.factorial : R) * h.dpow n δ := by
  induction n with
  | zero => simp [h.dpow_zero hd]
  | succ n ih =>
    have hm := h.mul_dpow (m := 1) (n := n) hd
    rw [h.dpow_one hd, Nat.add_comm 1 n] at hm
    have hc : (n+1).choose n = n+1 := by
      simpa using Nat.choose_symm (show 1 ≤ n+1 by omega)
    simp [hc] at hm
    rw [pow_succ', ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination (n.factorial : R) * hm

theorem pd_nilpotent {p a N : ℕ} (hp : (p : R)^a = 0) (hn : p^a ∣ N.factorial) :
    δ^N = 0 := by
  obtain ⟨m, hm⟩ := hn
  rw [pd_power h hd, hm, Nat.cast_mul, Nat.cast_pow, hp, zero_mul, zero_mul]

theorem pd_taylor {p a N : ℕ} (hp : (p : R)^a = 0) (hn : p^a ∣ N.factorial)
    (P : R[X]) (x : R) :
    P.eval (x + δ) = ∑ n ∈ Finset.range N,
      (taylor x P).coeff n * (n.factorial : R) * h.dpow n δ := by
  have ev : P.eval (x + δ) = (taylor x P).eval δ := by
    change P.eval (x + δ) = (P.comp (X + C x)).eval δ
    rw [eval_comp, eval_add, eval_X, eval_C, add_comm]
  rw [ev, eval_eq_sum_range]
  simp only [mul_assoc, ← pd_power h hd]
  rcases le_total N ((taylor x P).natDegree + 1) with hle | hle
  · symm
    refine Finset.sum_subset (Finset.range_mono hle) ?_
    intro n _ hn'
    have H : N ≤ n := not_lt.mp (fun e => hn' (Finset.mem_range.mpr e))
    rw [pow_eq_zero_of_le H (pd_nilpotent h hd hp hn), mul_zero]
  · refine Finset.sum_subset (Finset.range_mono hle) ?_
    intro n _ hn'
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hn'; omega),
      zero_mul]

end Q484.Crystal
