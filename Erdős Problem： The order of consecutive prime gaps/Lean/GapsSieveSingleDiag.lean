import GapsSieveSingleFold
import GapsSieveVarTail
open Finset
namespace Gaps.Sieve
variable {k W N m : ℕ}

private theorem supp_cut {s : ℝ} (hN : 1 < N) (hs : s ≤ 1) :
    support W ⌊(N:ℝ)^s⌋₊ ⊆ support W N := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have le : ⌊(N:ℝ)^s⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hn.le hs
  intro x hx
  obtain ⟨b,r⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨Icc_subset_Icc_right le b,r⟩

private theorem cut_log {d : ℕ} {s : ℝ} (hN : 1 < N)
    (hd : d ∈ support W ⌊(N:ℝ)^s⌋₊) : Real.log d / Real.log N ≤ s := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hl := Real.log_le_log (show (0:ℝ) < d by exact_mod_cast h1)
    ((Nat.le_floor_iff (show 0 ≤ (N:ℝ)^s by positivity)).mp h2)
  rw [Real.log_rpow (by positivity)] at hl
  exact (div_le_iff₀ (Real.log_pos hn)).mpr hl

theorem singleY_lb (hN : 1 < N) (i : Fin (k+1)) (e : Fin k → ℕ)
    (he : ∑ j, Real.log (e j) / Real.log N ≤ 1/40) :
    weightedMass W N (1/1000) (varG (k+1)) *
      (∏ j, varG (k+1) (Real.log (e j)/Real.log N)) ≤ singleY k W N i e := by
  unfold singleY weightedMass
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (supp_cut (W:=W) hN
    (show (1:ℝ)/1000 ≤ 1 by norm_num)) ?_)
  · apply sum_le_sum
    intro d hd
    unfold y
    rw [Fin.sum_univ_succAbove _ i,Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    have cut := cut_log hN hd
    rw [show taper (Real.log d / Real.log N + ∑ j, Real.log (e j) / Real.log N) = 1 by
      unfold taper
      rw [min_eq_left (by apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1/20 - 1/32)).mpr; linarith),max_eq_right zero_le_one]]
    exact le_of_eq (by ring)
  · intro a _ _
    have h : ∀ d : ℕ, 0 ≤ varG (k+1) (Real.log d / Real.log N) := by
      intro d
      have := varA_nonneg (k+1)
      have := Real.log_natCast_nonneg d
      have := Real.log_natCast_nonneg N
      unfold varG
      positivity
    exact mul_nonneg (mul_nonneg (le_max_left _ _) (prod_nonneg fun _ _ => h _)) (by positivity)

theorem single_diag (hN : 1 < N) (i : Fin (k+1)) (hv : VarEstimates (k+1) N W)
    (hm : 191 * (m:ℝ) ≤ Real.log (k+1)) :
    2.8 * (m:ℝ)/(k+1) * varB W N * varD W N (k+1)^(k+1) ≤ diag W N (singleY k W N i) := by
  have hb := hv.posB
  have hd := hv.posD
  have h1 := hv.single m (by simpa using hm)
  have h2 := hv.concentrated (n:=k) (by omega)
  have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  refine le_trans ?_ (h3.trans ?_)
  · rw [pow_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    have hz : 0 ≤ (m:ℝ)/(k+1)*varB W N*varD W N (k+1)*varD W N (k+1)^k := by positivity
    simp only [div_eq_mul_inv] at hz ⊢
    norm_num at hz ⊢
    linarith only [hz]
  rw [mul_sum]
  have sub : box k W ⌊(N:ℝ)^((1:ℝ)/20)⌋₊ ⊆ box k W N := fun _ h =>
    Fintype.mem_piFinset.mpr fun j => supp_cut hN (by norm_num) (Fintype.mem_piFinset.mp h j)
  unfold diag
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  apply sum_le_sum
  intro e _
  split_ifs with h
  · rw [prod_mul_distrib, prod_pow]
    have hx := singleY_lb (W:=W) hN i e h
    have hg : ∀ d : ℕ, 0 ≤ varG (k+1) (Real.log d / Real.log N) := by
      intro d
      have := varA_nonneg (k+1)
      have := Real.log_natCast_nonneg d
      have := Real.log_natCast_nonneg N
      unfold varG
      positivity
    have hp : 0 ≤ weightedMass W N (1/1000) (varG (k+1)) :=
      sum_nonneg fun _ _ => mul_nonneg (by positivity) (hg _)
    have H := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hp (prod_nonneg fun _ _ => hg _)) hx 2)
      (show 0 ≤ ∏ j, ((e j).totient:ℝ)⁻¹ by positivity)
    rw [mul_pow] at H
    exact le_trans (le_of_eq (by ring)) H
  · rw [mul_zero]
    positivity
#print axioms single_diag
end Gaps.Sieve
