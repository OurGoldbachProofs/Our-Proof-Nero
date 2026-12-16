import Q473Plus.Exact.CompositionScalar
namespace Q473Plus.Exact
open PowerSeries Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def scalarExp (p : ℕ) [Fact p.Prime] (n : ℕ) := (n.factorial : ℚ_[p])⁻¹
noncomputable def scalarLog (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  if n = 0 then (0 : ℚ_[p]) else (-1 : ℚ_[p])^(n+1) / n

theorem scalar_power (k n : ℕ) :
    coeff n ((exp ℚ_[p] - 1)^k) = logPower (scalarExp p) k n := by
  induction k generalizing n with
  | zero => simp [logPower,coeff_one]
  | succ k ih =>
    rw [pow_succ,coeff_mul,logPower,orderedConvolution]
    apply Finset.sum_congr rfl
    intro ij _
    rw [ih,map_sub]
    by_cases h : ij.2 = 0
    · simp [positivePart,h]
    · simp [positivePart,h,coeff_exp,coeff_one,scalarExp]

theorem scalar_inverse (n : ℕ) :
    (∑ k ∈ range (n+1), scalarLog p k • logPower (scalarExp p) k n) =
      if n = 1 then (1 : ℚ_[p]) else 0 := by
  have h := congrArg (coeff n) (subst_log_exp_sub_one ℚ_[p])
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp)),coeff_X] at h
  rw [finsum_eq_sum_of_support_subset _ (s := range (n+1))] at h
  · refine Eq.trans ?_ h
    apply sum_congr rfl
    intro k _
    rw [scalar_power,coeff_log]
    simp [scalarLog]
  · intro k hk
    change k ∈ range (n+1)
    rw [mem_range]
    by_contra! hn
    apply hk
    dsimp only
    rw [scalar_power,logPower_zero _ _ _ (by omega),smul_zero]
end Q473Plus.Exact
