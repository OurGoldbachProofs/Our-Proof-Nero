import GapsSieveVarWeight
open Finset Filter MeasureTheory
namespace Gaps.Sieve
noncomputable section
private theorem coordinate_le {N d : ℕ} (hN : 1 < N) (hd : 1 ≤ d) (x : ℝ) :
    d ≤ ⌊(N : ℝ)^x⌋₊ ↔ Real.log d / Real.log N ≤ x := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [Nat.le_floor_iff (Real.rpow_nonneg hn'.le _), div_le_iff₀ (Real.log_pos hn),
    ← Real.log_rpow hn', Real.log_le_log_iff hd' (Real.rpow_pos_of_pos hn' x)]

theorem weightedMass_variation {N W : ℕ} (hN : 1 < N)
    {a b τ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (osc : ∀ t ∈ Set.Icc a b, |f t - f a| ≤ τ) :
    |weightedMass W N b f - weightedMass W N a f -
      f a * (mass W ⌊(N : ℝ)^b⌋₊ - mass W ⌊(N : ℝ)^a⌋₊)| ≤
      τ * (mass W ⌊(N : ℝ)^b⌋₊ - mass W ⌊(N : ℝ)^a⌋₊) := by
  have sub : support W ⌊(N : ℝ)^a⌋₊ ⊆ support W ⌊(N : ℝ)^b⌋₊ := by
    intro d hd
    obtain ⟨hd,hw⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,(coordinate_le hN lo b).mpr
      (((coordinate_le hN lo a).mp hi).trans hab)⟩,hw⟩
  unfold weightedMass mass
  rw [← sum_sdiff_eq_sub sub, ← sum_sdiff_eq_sub sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,he⟩ := mem_sdiff.mp hd
  obtain ⟨hd,hw⟩ := mem_filter.mp hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have lower : a ≤ Real.log d / Real.log N := by
    by_contra! bad
    exact he (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,(coordinate_le hN lo a).mpr bad.le⟩,hw⟩)
  have hp : 0 ≤ (d.totient : ℝ)⁻¹ := by positivity
  rw [mul_comm (f a), ← mul_sub, abs_mul, abs_of_nonneg hp, mul_comm τ]
  exact mul_le_mul_of_nonneg_left (osc _ ⟨lower,(coordinate_le hN lo b).mp hi⟩) hp

theorem weightedMass_zero (N W : ℕ) (f : ℝ → ℝ) :
    weightedMass W N 0 f = f 0 * mass W ⌊(N : ℝ)^(0 : ℝ)⌋₊ := by
  unfold weightedMass mass
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  have h := mem_Icc.mp (mem_filter.mp hd).1
  simp at h
  have : d = 1 := by omega
  subst d
  simp

theorem integral_variation {a b τ : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (osc : ∀ t ∈ Set.Icc a b, |f t - f a| ≤ τ) :
    |(∫ t in a..b, f t) - f a * (b-a)| ≤ τ * (b-a) := by
  have h : ‖∫ t in a..b, f t - f a‖ ≤ τ * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le hab] at hx
    exact osc x ⟨hx.1.le,hx.2⟩
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab), mul_comm (b-a)] at h
  exact h
end
end Gaps.Sieve
