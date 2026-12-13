import Mathlib
open Finset Filter
namespace SymPrime
theorem shift_abs_total (f : ℕ → ℝ) (mono : Monotone f) (pos : ∀ k, 0 ≤ f k)
    (N : ℕ) (j : ℤ) (hN : j.natAbs ≤ N) :
    (∑ k ∈ Ico N (2*N), |f ((k:ℤ)+j).toNat - f k|) ≤
      (2 * j.natAbs : ℝ) * f (3*N) := by
  let a := N - j.natAbs
  let d := 2*j.natAbs
  let g := fun i => f (a+i)
  have h : (∑ i ∈ range N, g (d+i)) + ∑ i ∈ range d, g i =
      (∑ i ∈ range d, g (N+i)) + ∑ i ∈ range N, g i := by
    rw [add_comm, ← sum_range_add, add_comm (∑ i ∈ range d, g (N+i)), ← sum_range_add, Nat.add_comm]
  have hb : (∑ i ∈ range d, g (N+i)) ≤ (2 * j.natAbs : ℝ) * f (3*N) := by
    calc
      _ ≤ ∑ _i ∈ range d, f (3*N) := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact mono (show a+(N+i) ≤ 3*N by unfold a d at *; omega)
      _ = _ := by simp [d]
  have nonneg : 0 ≤ ∑ i ∈ range d, g i := sum_nonneg fun i _ => pos _
  rw [sum_Ico_eq_sum_range, show 2*N-N=N by omega]
  refine le_trans (b := ∑ i ∈ range N, (g (d+i) - g i)) (sum_le_sum ?_) ?_
  · intro i _
    unfold g a d
    apply abs_sub_le_iff.mpr
    constructor <;> apply sub_le_sub <;> apply mono <;> omega
  · rw [sum_sub_distrib]
    linarith

end SymPrime
