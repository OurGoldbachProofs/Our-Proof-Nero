import Mathlib

namespace Q484.Spectral
open Real

variable {ι : Type*} [Fintype ι]

private theorem patternMass (v : ι → ℝ) (m : ℝ) (hv : ∀ i, 0 ≤ v i)
    (hm : 0 ≤ m) (hs : ∑ i, v i = Fintype.card ι * m) :
    ∑ i, -(v i * log (v i)) ≤ (Fintype.card ι : ℝ) * -(m * log m) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    rw [mul_zero] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv i)).mp hs
    simp [show ∀ i, v i = 0 from fun i => hz i (Finset.mem_univ i)]
  have ht (i : ι) : -(v i * log (v i)) ≤ m - v i - v i * log m := by
    rcases (hv i).eq_or_lt with e | e
    · simpa [← e] using h.le
    have hh := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos h e)) e.le
    rw [Real.log_div h.ne' e.ne', sub_mul, sub_mul, div_mul_cancel₀ _ e.ne'] at hh
    linarith only [hh]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

noncomputable def patternEntropy (x : ℝ) : ℝ :=
  (-((1-x)*log (1-x)) - x*log x)/log 2 + x

theorem patternEntropySum (v : ι → ℝ) (m : ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hs : ∑ i, v i = Fintype.card ι * m) :
    ∑ i, patternEntropy (v i) ≤ (Fintype.card ι : ℝ) * patternEntropy m := by
  have hc := patternMass (fun i => 1-v i) (1-m) (fun i => sub_nonneg.mpr (hv i).2)
    (sub_nonneg.mpr hm.2) (by
      rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring)
  have hd := patternMass v m (fun i => (hv i).1) hm.1 hs
  unfold patternEntropy
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hs, mul_add, ← mul_div_assoc]
  refine add_le_add ?_ le_rfl
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hc hd ⊢
  linarith only [hc, hd]

theorem patternCost (v cost : ι → ℝ) (m ρ copies M A L : ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hs : ∑ i, v i = Fintype.card ι * m) (hr : m ≤ ρ)
    (hn : 0 ≤ copies) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (hc : ∀ i, cost i ≤ copies * (M + v i * A + L * patternEntropy (v i))) :
    ∑ i, cost i ≤ (Fintype.card ι : ℝ) * copies * (M + ρ * A + L * patternEntropy m) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (patternEntropySum v m hv hm hs) hl
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr ha)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  rw [mul_comm (Fintype.card ι : ℝ) copies, mul_assoc copies]
  apply mul_le_mul_of_nonneg_left _ hn
  linarith only [h, k]

end Q484.Spectral
