import MultTailBase
namespace Multiples
open Finset

private lemma tail_part {n h : ℕ} (hh : 0 < h) (hn : h < n)
    {y a : ℝ} (ylo : (n:ℝ) < y + 1) (ahi : 0 ≤ a) (yhi : y ≤ a*(n-(h:ℝ)))
    {c : ℝ} (hc : 0 ≤ c) :
    c * tailFrac n h ≤ ∑ m ∈ range n, (if y/m ≤ a then c else 0)/(m:ℝ) := by
  calc
    _ ≤ c * (∑ m ∈ Ico (n-h) n, 1/(m:ℝ)) := mul_le_mul_of_nonneg_left (tail_sum hh hn) hc
    _ = ∑ m ∈ Ico (n-h) n, (if y/m ≤ a then c else 0)/(m:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have l := (mem_Ico.mp hi).1
      have ii : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
      have le : y/i ≤ a := by
        apply (div_le_iff₀ ii).mpr
        exact yhi.trans (mul_le_mul_of_nonneg_left (by rw [← Nat.cast_sub hn.le]; exact_mod_cast l) ahi)
      rw [if_pos le]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => div_nonneg (by split <;> simp [hc]) (by positivity))

theorem tail_bound (w : ℝ → ℝ) (nn : ∀ x, 0 ≤ w x)
    (major : ∀ x : ℝ, 1 < x → (if x ≤ 2 then 1 else 0) + (if x ≤ 5/3 then 17/40 else 0)
      + (if x ≤ 3/2 then 23/40 else 0) ≤ w x)
    {y : ℝ} (hy : 7 < y) :
    1+1/500 ≤ ∑ m ∈ range ⌈y⌉₊, w (y/m)/m := by
  let n := ⌈y⌉₊
  have lo : (n:ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have up : y ≤ (n:ℝ) := Nat.le_ceil y
  have hn : 7 < n := by exact_mod_cast (show (7:ℝ) < n by linarith)
  have a := tail_part (n:=n) (h:=n/2) (by omega) (by omega) lo
    (show (0:ℝ) ≤ 2 by norm_num) (by
      have : 2*((n/2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      linarith) (show (0:ℝ) ≤ 1 by norm_num)
  have b := tail_part (n:=n) (h:=2*n/5) (by omega) (by omega) lo
    (show (0:ℝ) ≤ 5/3 by norm_num) (by
      have : 5*((2*n/5:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show 5*(2*n/5) ≤ 2*n by omega)
      linarith) (show (0:ℝ) ≤ 17/40 by norm_num)
  have c := tail_part (n:=n) (h:=n/3) (by omega) (by omega) lo
    (show (0:ℝ) ≤ 3/2 by norm_num) (by
      have : 3*((n/3:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
      linarith) (show (0:ℝ) ≤ 23/40 by norm_num)
  rw [one_mul] at a
  refine (tail_num hn).trans ((add_le_add (add_le_add a b) c).trans ?_)
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  by_cases zero : m = 0
  · simp [zero]
  have mp : (0:ℝ) < m := by positivity
  have lt : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from mem_range.mp hm)
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (major _ ((lt_div_iff₀ mp).mpr (by linarith))) mp.le
#print axioms tail_bound
end Multiples
