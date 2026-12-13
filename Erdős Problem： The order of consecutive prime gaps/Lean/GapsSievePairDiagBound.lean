import GapsSievePairDiagBase
open Finset
namespace Gaps.Sieve
variable {K : ℕ}
theorem pair_var_bounds (K N d : ℕ) :
    0 ≤ varG K (Real.log d / Real.log N) ∧ varG K (Real.log d / Real.log N) ≤ 1 := by
  have ha := mul_nonneg (varA_nonneg K)
    (div_nonneg (Real.log_natCast_nonneg d) (Real.log_natCast_nonneg N))
  unfold varG
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem pair_ratio_bounds (W N K : ℕ) :
    0 ≤ weightedMass W N (1/20) (varG K) / mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ∧
    weightedMass W N (1/20) (varG K) / mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ ≤ 1 := by
  have sub : support W ⌊(N:ℝ)^(1/20:ℝ)⌋₊ ⊆ support W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ := by
    apply filter_subset_filter
    apply Icc_subset_Icc_right
    apply Nat.floor_mono
    rcases N.eq_zero_or_pos with rfl|hn
    · norm_num [Real.zero_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have nn : 0 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ := sum_nonneg fun _ _ => by positivity
  refine ⟨div_nonneg (sum_nonneg fun d _ => mul_nonneg (by positivity)
    (pair_var_bounds K N d).1) nn,?_⟩
  rcases nn.eq_or_lt with e|p
  · rw [← e]; simp
  rw [div_le_iff₀ p, one_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  exact sum_le_sum fun d _ => mul_le_of_le_one_right (by positivity) (pair_var_bounds K N d).2

theorem pairEntry_bounds (W N : ℕ) (i j k : Fin K) (d : ℕ) :
    0 ≤ pairEntry W N i j k d ∧ pairEntry W N i j k d ≤ 1 := by
  unfold pairEntry
  split_ifs
  all_goals first | exact pair_ratio_bounds W N K | exact pair_var_bounds K N d | norm_num

theorem pairEnvelope_nonneg (W N : ℕ) (i j : Fin K) (d : Fin K → ℕ) :
    0 ≤ pairEnvelope W N i j d :=
  prod_nonneg fun k _ => (pairEntry_bounds W N i j k (d k)).1

theorem pairEnvelope_le_one (W N : ℕ) (i j : Fin K) (d : Fin K → ℕ) :
    pairEnvelope W N i j d ≤ 1 :=
  by
    rw [pairEnvelope]
    exact (Finset.prod_le_prod₀ (s := univ) (fun k _ => (pairEntry_bounds W N i j k (d k)).1)
      (fun k _ => (pairEntry_bounds W N i j k (d k)).2)).trans_eq (by simp)

#print axioms pairEnvelope_le_one
end Gaps.Sieve
