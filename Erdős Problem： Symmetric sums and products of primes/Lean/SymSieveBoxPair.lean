import SymSieveBoxPower
import SymSieveCollision
open Finset Filter
open scoped BigOperators
namespace SymPrime.Sieve
noncomputable section
open scoped Classical
theorem box_pair {r X : ℕ} {K C E : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (he : 0 ≤ E)
    (h : ∀ a b : ℕ, b ≤ X → ∑ d ∈ Ico a b, collision C d ≤ K*((b-a:ℕ):ℝ)+E)
    (a b : Fin r → ℕ) (hb : ∀ i, b i ≤ X) (i j : Fin (r+1)) :
    (∑ u ∈ Fintype.piFinset (fun t => Ico (a t) (b t)), if i < j then collision C
      ((Fin.cons 0 u : Fin (r+1) → ℕ) j - (Fin.cons 0 u : Fin (r+1) → ℕ) i) else 1)
      ≤ (K+1)*∏ t, (((b t-a t:ℕ):ℝ)+E) := by
  let B := fun t => Ico (a t) (b t)
  have card : (#(Fintype.piFinset B) : ℝ) = ∏ t, ((b t-a t:ℕ):ℝ) := by
    simp [Fintype.card_piFinset,B]
  by_cases ij : i < j
  · simp only [if_pos ij]
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ij))
    by_cases hn : (B j).Nonempty
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < #(B j) by exact_mod_cast card_pos.mpr hn)
      refine le_trans (line_avg B j _ ((K+1)*((b j-a j:ℕ):ℝ)+E) ?_) ?_
      · intro u _
        have eq (x : ℕ) : (Fin.cons 0 (Function.update u j x) : Fin (r+1) → ℕ) i =
            (Fin.cons 0 u : Fin (r+1) → ℕ) i := by
          cases i using Fin.cases with
          | zero => simp
          | succ k => simp [show k ≠ j by intro e; subst k; exact lt_irrefl _ ij]
        simp only [eq, Fin.cons_succ, Function.update_self]
        exact shift_avg hc hk h _ _ _ (hb j)
      · rw [card, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ (fun t => ((b t-a t:ℕ):ℝ)+E) (mem_univ j)]
        simp only [B,Nat.card_Ico]
        have aux : (∏ t ∈ univ.erase j, ((b t-a t:ℕ):ℝ)) ≤ ∏ t ∈ univ.erase j, (((b t-a t:ℕ):ℝ)+E) := by
          gcongr
          exact le_add_of_nonneg_right he
        have aux' : (K+1)*((b j-a j:ℕ):ℝ)+E ≤ (K+1)*(((b j-a j:ℕ):ℝ)+E) := by nlinarith
        apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left aux (by positivity)) aux' (by positivity) (by positivity))
        exact le_of_eq (by ring)
    · have emp : Fintype.piFinset B = ∅ := eq_empty_of_forall_notMem fun u hu =>
        hn ⟨_,Fintype.mem_piFinset.mp hu j⟩
      rw [show Fintype.piFinset (fun t => Ico (a t) (b t)) = ∅ from emp, sum_empty]
      positivity
  · simp only [if_neg ij,sum_const,nsmul_eq_mul,mul_one]
    rw [show (#(Fintype.piFinset (fun t => Ico (a t) (b t))) : ℝ) = _ from card]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (show 1 ≤ K+1 by linarith))
    gcongr
    exact le_add_of_nonneg_right he

