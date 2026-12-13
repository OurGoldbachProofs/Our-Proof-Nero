import GapsSieveSingleFold
import GapsSieveBounds
open Finset
namespace Gaps.Sieve
variable {k W N : ℕ} {i : Fin (k+1)} {d : Fin k → ℕ}

private theorem single_insert {a : ℕ} (ha : a ∈ support W N) (hd : d ∈ box k W N) :
    i.insertNth a d ∈ box (k+1) W N := by
  apply Fintype.mem_piFinset.mpr
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · simpa using ha
  · intro j
    simpa using Fintype.mem_piFinset.mp hd j

theorem single_abs (hN : 1 < N) (i : Fin (k+1)) (hd : d ∈ box k W N) :
    |singleY k W N i d| ≤ mass W N := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a ha
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (a.totient:ℝ)⁻¹ by positivity)]
  exact mul_le_of_le_one_left (by positivity) (y_abs hN (single_insert ha hd))

theorem single_nonzero (hN : 1 < N) (hd : d ∈ box k W N) (hy : singleY k W N i d ≠ 0) :
    (∏ j, (d j:ℝ)) ≤ (N:ℝ)^(1/20:ℝ) := by
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero hy
  have hh := y_nonzero hN (single_insert (i:=i) ha hd) (left_ne_zero_of_mul h)
  rw [Fin.prod_univ_succAbove _ i] at hh
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at hh
  exact le_trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (mem_Icc.mp (mem_filter.mp ha).1).1 : (1:ℝ) ≤ a)) hh

theorem single_good {w : ℕ} {H : Fin (k+1) → ℕ} (h : Good w W N H)
    (i : Fin (k+1)) :
    Good w W N (H ∘ i.succAbove) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ W → ∀ j, H (i.succAbove j) % p ≠ H i % p := by
  exact ⟨⟨h.pos,h.small,fun p hp hn => (h.inj p hp hn).comp (Fin.succAbove_right_injective),
    fun j => h.bound _⟩, fun p hp hn j eq => Fin.succAbove_ne i j (h.inj p hp hn eq)⟩
#print axioms single_good
#print axioms single_abs
#print axioms single_nonzero
end Gaps.Sieve
