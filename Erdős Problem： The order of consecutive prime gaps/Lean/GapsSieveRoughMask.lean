import GapsSieveRoughLip
open Finset
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}

def roughCoeff (N p b : ℕ) (H r : Fin K → ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin K)).powerset, y N (insertP p r S) * ∏ j ∈ S, crtEntry p (H j) b

def roughConst (K : ℕ) := (2:ℝ)^K * (54 + varA K)

theorem rough_coeff_bound {N p b : ℕ} (H r : Fin K → ℕ)
    (hr : ∀ j, 0 < r j) (hN : 1 < N) (hp : p.Prime) (i : Fin K) (hi : p ∣ b + H i) :
    |roughCoeff N p b H r| ≤ roughConst K * (Real.log p / Real.log N) := by
  have hi' : i ∈ (univ : Finset (Fin K)) := mem_univ _
  unfold roughCoeff
  rw [← insert_erase hi',sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  have hu : 0 ≤ Real.log p / Real.log N :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Real.log_nonneg (by exact_mod_cast hN.le))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((54+varA K)*(Real.log p / Real.log N)) ?_).trans ?_)
  · intro S hS
    have h : i ∉ S := fun k => notMem_erase _ _ ((mem_powerset.mp hS) k)
    have h1 : insertP p r (insert i S) = Function.update (insertP p r S) i (p * insertP p r S i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [insertP,h]
      · simp [insertP,e]
    rw [prod_insert h,show crtEntry p (H i) b = -1 by simp [crtEntry,hi], neg_one_mul,mul_neg,
      ← sub_eq_add_neg,← sub_mul,abs_mul,h1]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_)
    · exact rough_shift hN hp _ (fun j => by unfold insertP; split; exact Nat.mul_pos hp.pos (hr j); exact hr j) i
    · rw [Finset.abs_prod]
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro j _
      unfold crtEntry
      split
      · norm_num
      · have p2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
        rw [abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ (by linarith)
  · rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,roughConst,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (add_nonneg (by norm_num) (varA_nonneg _)) hu)
    exact pow_le_pow_right₀ (by norm_num) (by simp)
#print axioms rough_coeff_bound
end
end Gaps.Sieve
