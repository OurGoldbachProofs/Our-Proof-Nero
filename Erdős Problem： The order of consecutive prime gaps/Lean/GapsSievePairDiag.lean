import GapsSievePairDiagBound
open Finset
namespace Gaps.Sieve
variable {K W N m : ℕ} {i j : Fin K}

private theorem cut_sum (W N X : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ support W N, (if d ≤ X then f d else 0)^2 * (d.totient:ℝ)⁻¹) ≤
      ∑ d ∈ support W X, (d.totient:ℝ)⁻¹ * f d ^ 2 := by
  calc
    _ = ∑ d ∈ (support W N).filter (· ≤ X), (d.totient:ℝ)⁻¹ * f d ^ 2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro d hd
      obtain ⟨hd,le⟩ := mem_filter.mp hd
      obtain ⟨hd,free⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1,le⟩,free⟩

private theorem large_entry (hv : VarEstimates K N W) (hm : Real.log K ≤ 193*m)
    (hb : varB W N / 5 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊) :
    (∑ d ∈ support W ⌊(N:ℝ)^(1/5:ℝ)⌋₊, (d.totient:ℝ)⁻¹ *
      (weightedMass W N (1/20) (varG K) / mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊)^2) ≤
       varD W N K * (14.75 * ((m:ℝ)/K)) := by
  have hp := lt_of_lt_of_le (div_pos hv.posB (by norm_num : (0:ℝ)<5)) hb
  rw [← sum_mul]
  change mass W _ * _ ≤ _

  have hd := hv.posD
  have h := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ varD W N K * (14.75 * ((m:ℝ)/K)) by positivity)
  have e := hv.pair m hm
  field_simp
  simp only [div_eq_mul_inv] at h e ⊢
  linarith only [h,e]

theorem pair_diag (hne : i ≠ j) (hv : VarEstimates K N W) (hm : Real.log K ≤ 193*m)
    (hb : varB W N / 5 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊) :
    diag W N (pairEnvelope W N i j) ≤ 218*((m:ℝ)/K)^2 * varD W N K ^ K := by
  have hd := hv.posD
  calc
    _ = ∏ k, ∑ d ∈ support W N, pairEntry W N i j k d ^ 2 * (d.totient:ℝ)⁻¹ := by
      rw [← sum_prod_piFinset (support W N)
        (fun k d => pairEntry W N i j k d ^ 2 * (d.totient:ℝ)⁻¹)]
      unfold diag box pairEnvelope
      apply sum_congr rfl
      intro d _
      simp only [sq, prod_mul_distrib]
    _ ≤ ∏ k, varD W N K * (if k = i then 14.75*((m:ℝ)/K) else 1) *
        (if k = j then 14.75*((m:ℝ)/K) else 1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
      intro k _
      by_cases hi : k = i
      · subst k
        simp only [pairEntry, true_or, ite_true, ite_eq_right hne, mul_one]
        exact (cut_sum _ _ _ _).trans (large_entry hv hm hb)
      by_cases hj : k = j
      · subst k
        simp only [pairEntry, or_true, ite_true, ite_eq_right hi, mul_one]
        exact (cut_sum _ _ _ _).trans (large_entry hv hm hb)
      simp only [pairEntry, hi, hj, or_self, ite_false, mul_one]
      exact cut_sum W N _ (fun d => varG K (Real.log d / Real.log N))
    _ ≤ _ := by
      simp only [prod_mul_distrib, Fintype.prod_ite_eq', prod_const, card_univ, Fintype.card_fin]
      nlinarith only [show 0 ≤ ((m:ℝ)/K)^2 * varD W N K ^ K by positivity]

theorem pair_diag_of_le {f : (Fin K → ℕ) → ℝ}
    (hne : i ≠ j) (hv : VarEstimates K N W) (hm : Real.log K ≤ 193*m)
    (hb : varB W N / 5 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊)
    (h : ∀ d ∈ box K W N, |f d| ≤ pairEnvelope W N i j d) :
    diag W N f ≤ 218*((m:ℝ)/K)^2 * varD W N K ^ K := by
  apply le_trans _ (pair_diag hne hv hm hb)
  apply sum_le_sum
  intro d hd
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h d hd) 2

#print axioms pair_diag_of_le
end Gaps.Sieve
