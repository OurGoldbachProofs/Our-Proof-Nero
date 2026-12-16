import Mathlib

namespace Q484.TraceFull
open Real

theorem stateEmbeddings {I H : Type} [Fintype I] [Fintype H]
    {A s d U ρ : ℕ} (ha : 0 < A) (hi : 0 < Fintype.card I)
    (hh : 0 < Fintype.card H) (_hd : 0 < d) (hu : 40 ≤ U)
    (hs : (s:ℝ) + logb 2 d ≤ (U:ℝ)/2)
    (size : logb 2 ((A:ℝ)*Fintype.card I*Fintype.card H) ≤
      (s:ℝ) + logb 2 d + 1/(U:ℝ)^201)
    (rank : (ρ:ℝ) / ((A:ℝ)*Fintype.card I*Fintype.card H) ≤ ((U:ℝ)^500)⁻¹) :
    Nonempty ((Fin A × (I × H)) ↪ Fin (2^U)) ∧ Nonempty (Fin ρ ↪ Fin (2^U)) := by
  have hu' : (40 : ℝ) ≤ U := by exact_mod_cast hu
  have h1 : (1 : ℝ) ≤ U := by linarith
  have hsmall : 1/(U:ℝ)^201 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ h1)
  have cap : (A:ℝ)*Fintype.card I*Fintype.card H ≤ (2:ℝ)^U := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    have hl : 0 < log 2 := log_pos (by norm_num)
    exact ((div_le_iff₀ hl).mp size).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs,hsmall,hu']) hl.le)
  have hρ : (ρ:ℝ) ≤ (2:ℝ)^U := by
    have hle : ((U:ℝ)^500)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      exact div_le_self zero_le_one (one_le_pow₀ h1)
    have h := (div_le_iff₀ (by positivity)).mp (rank.trans hle)
    rw [one_mul] at h
    exact h.trans cap
  constructor
  · apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
    exact_mod_cast cap
  · apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    exact_mod_cast hρ

theorem stateCard {U : ℕ} (hu : 40 ≤ U) :
    Fintype.card (Fin (2^U)) + Fintype.card (Fin (2^U)) ≤ 2^(2*U^2) := by
  simp only [Fintype.card_fin]
  rw [← mul_two, ← pow_succ]
  exact pow_le_pow_right₀ (by decide) (by nlinarith)

end Q484.TraceFull
