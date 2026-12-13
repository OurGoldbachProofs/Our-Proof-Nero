import Mathlib
open Finset Filter
open scoped Classical
namespace Gaps.Sieve

private theorem union_weight {K : ℕ} (X : ℕ) (H : Fin K → ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    (if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ X ∧ p ∣ n + H i) then w n else 0) ≤
      ∑ i, ∑ p ∈ (Icc 2 X).filter Nat.Prime, if p ∣ n + H i then w n else 0 := by
  have nn : ∀ (i : Fin K) (p : ℕ), 0 ≤ if p ∣ n + H i then w n else 0 := by
    intro i p
    split <;> [exact hw n; exact le_rfl]
  split
  · next h =>
      obtain ⟨i,p,hp,hx,hd⟩ := h
      have hm : p ∈ (Icc 2 X).filter Nat.Prime := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hx⟩,hp⟩
      apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun p _ => nn i p) (mem_univ i))
      simpa only [if_pos hd] using single_le_sum (f := fun p => if p ∣ n + H i then w n else 0)
        (fun p _ => nn i p) hm
  · exact sum_nonneg fun i _ => sum_nonneg fun p _ => nn i p

theorem rough_union_at_aux (K : ℕ) (C ε c : ℝ) (hC : 0 ≤ C) (he : 0 < ε)
    (hc : c ≤ 0.01) (small : 2*K*C*c^2 ≤ ε/2)
    (logs : ∀ N : ℕ, 1 < N →
      (∑ p ∈ (Icc 2 ⌊(N:ℝ)^c⌋₊).filter Nat.Prime, (Real.log p / Real.log N)^2 / p) ≤ 2*c^2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (H : Fin K → ℕ) (w : ℕ → ℝ) (R : ℝ),
      (∀ n, 0 ≤ w n) → (N:ℝ)^(0.99:ℝ) ≤ R →
      (∀ i : Fin K, ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ →
        (∑ n ∈ Ioc N (2*N), if p ∣ n + H i then w n else 0) ≤
          C * (Real.log p / Real.log N)^2 / p * R + (N:ℝ)^(0.97:ℝ)) →
      (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
        then w n else 0) ≤ ε*R := by
  have t : Tendsto (fun N : ℕ => (N:ℝ)^(0.01:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,t.eventually_ge_atTop ((K : ℝ)/(ε/2))] with N hn big
  intro H w R hw hr localBound
  have hR : 0 ≤ R := (by positivity : 0 ≤ (N:ℝ)^(0.99:ℝ)).trans hr
  have hpos : 0 < (N:ℝ) := by positivity
  let P := (Icc 2 ⌊(N:ℝ)^c⌋₊).filter Nat.Prime
  have size : (P.card:ℝ) ≤ (N:ℝ)^(0.01:ℝ) := by
    have h : P.card ≤ ⌊(N:ℝ)^c⌋₊ := by
      apply le_trans (card_filter_le _ _)
      rw [Nat.card_Icc]
      omega
    exact ((Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg hpos.le c))).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) hc)
  have err : (K:ℝ) * (P.card * (N:ℝ)^(0.97:ℝ)) ≤ ε/2 * R := by
    calc
      _ ≤ (ε/2 * (N:ℝ)^(0.01:ℝ)) * ((N:ℝ)^(0.01:ℝ) * (N:ℝ)^(0.97:ℝ)) :=
        mul_le_mul ((div_le_iff₀' (by positivity : 0 < ε/2)).mp big)
          (mul_le_mul_of_nonneg_right size (by positivity)) (by positivity) (by positivity)
      _ = ε/2 * (N:ℝ)^(0.99:ℝ) := by
        rw [mul_assoc,← Real.rpow_add hpos,← Real.rpow_add hpos]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  apply le_trans (sum_le_sum fun n _ => union_weight ⌊(N:ℝ)^c⌋₊ H w hw n)
  rw [sum_comm]
  apply le_trans (b := ∑ _i : Fin K, ∑ p ∈ P,
    (C * ((Real.log p / Real.log N)^2 / p) * R + (N:ℝ)^(0.97:ℝ)))
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_div_assoc]
    exact localBound i p (mem_filter.mp hp).2 (mem_Icc.mp (mem_filter.mp hp).1).2
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
      ← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,mul_add]
    have main := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (logs N hn) hC) hR)
      (Nat.cast_nonneg K)
    change (K:ℝ) * (C * (∑ p ∈ P, (Real.log p / Real.log N)^2 / p) * R) + _ ≤ _
    apply le_trans (add_le_add main err)
    linarith only [mul_le_mul_of_nonneg_right small hR]

#print axioms rough_union_at_aux
end Gaps.Sieve
