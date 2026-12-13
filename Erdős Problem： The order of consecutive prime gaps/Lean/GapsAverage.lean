import GapsClassAPI
open Finset Filter
namespace Gaps
noncomputable section
variable {K m N : ℕ} {H : Fin K → ℕ} {S : Finset ℕ}

def averageWeights (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) :=
  (∑ b ∈ S, f b n) / S.card

theorem Moments.average {f : ℕ → ℕ → ℝ} (hs : 0 < S.card)
    (per : ∀ b ∈ S, Moments m N H (f b)) :
    Moments m N H (averageWeights S f) := by
  classical
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hs
  constructor
  · exact fun n => div_nonneg (sum_nonneg fun b hb => (per b hb).nonneg n) pos.le
  · unfold averageWeights
    rw [← sum_div, sum_comm]
    simp only [sum_congr rfl (fun b hb => (per b hb).norm), sum_const, nsmul_eq_mul, mul_one]
    exact div_self pos.ne'
  · unfold averageWeights
    simp only [div_mul_eq_mul_div,sum_mul]
    rw [← sum_div,sum_comm,le_div_iff₀ pos,mul_comm]
    conv_lhs => rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun b hb => by simpa only [div_mul_eq_mul_div] using (per b hb).mean
  · intro i j ne
    have eq : ∀ n : ℕ, (if i ∈ selected H n ∧ j ∈ selected H n then
        averageWeights S f n else 0) =
        (∑ b ∈ S, if i ∈ selected H n ∧ j ∈ selected H n then f b n else 0) / S.card := by
      intro n
      unfold averageWeights
      by_cases h : i ∈ selected H n ∧ j ∈ selected H n
      · simp only [if_pos h]
      · simp only [if_neg h, sum_const_zero, zero_div]
    simp only [eq]
    rw [← sum_div,sum_comm,div_le_iff₀ pos,mul_comm _ (S.card:ℝ)]
    conv_rhs => rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun b hb => (per b hb).pair i j ne

theorem average_support {W : ℕ} {c T : ℝ} {f : ℕ → ℕ → ℝ}
    (hs : 0 < S.card) (sub : S ⊆ range W) (per : ∀ b ∈ S, Moments m N H (f b))
    (hT : 0 ≤ T)
    {n : ℕ} (hb : ∀ b ∈ S, f b n ≤ T ∧ (0 < f b n →
      n ≡ b [MOD W] ∧ ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i)) :
    averageWeights S f n ≤ T/S.card ∧
    (0 < averageWeights S f n → ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i) := by
  classical
  have eq : ∀ b ∈ S, f b n ≠ 0 → n % W = b := by
    intro b subb ne
    exact (show n % W = b % W from ((hb b subb).2 (lt_of_le_of_ne ((per b subb).nonneg n) ne.symm)).1).trans
      (Nat.mod_eq_of_lt (mem_range.mp (sub subb)))
  have sum : ∑ b ∈ S, f b n = if n % W ∈ S then f (n % W) n else 0 := by
    split
    · next h =>
        apply sum_eq_single_of_mem _ h
        intro b h hn
        by_contra ne
        exact hn (eq b h ne).symm
    · next h =>
        apply sum_eq_zero
        intro b h' 
        by_contra ne
        exact h ((eq b h' ne).symm ▸ h')
  unfold averageWeights
  rw [sum]
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hs
  split
  · next h =>
      refine ⟨div_le_div_of_nonneg_right (hb _ h).1 pos.le,fun p => ((hb _ h).2 ?_).2⟩
      exact (div_pos_iff_of_pos_right pos).mp p
  · simp only [zero_div,lt_self_iff_false,false_implies,and_true]
    exact div_nonneg hT pos.le

#print axioms Moments.average
#print axioms average_support
end
end Gaps
