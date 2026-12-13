import GapsSievePairDiagBase
open Finset Filter
namespace Gaps.Sieve
noncomputable section

theorem pair_mass_one (W N : ℕ) (hN : 1 < N) : 1 ≤ mass W N := by
  have h : 1 ∈ support W N := by simp [support,hN.le]
  simpa [mass] using single_le_sum (f := fun d : ℕ => (d.totient:ℝ)⁻¹) (fun _ _ => by positivity) h

theorem pair_mass_upper :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^(0.01:ℝ) →
      mass W N ≤ 2 * varB W N := by
  filter_upwards [harmonic_asymp (C := 0.01) (s := 1) (ε := 1) zero_le_one one_pos]
    with N hN
  intro W hw h
  have hp := Nat.totient_pos.mpr hw
  have h' := (hN W hw h).2
  rw [Real.rpow_one,Nat.floor_natCast] at h'
  apply le_of_mul_le_mul_left _ (show 0 < (W:ℝ) / W.totient by positivity)
  convert h' using 1
  unfold varB
  field_simp
  ring

theorem pair_scale_error {K m : ℕ} (hK : 3 ≤ K) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W →
      (W:ℝ) ≤ (N:ℝ)^(0.01:ℝ) → VarEstimates K N W →
      (N:ℝ)^(0.96:ℝ) + N/(W:ℝ) * (ε * mass W N ^ K) ≤
        N/(W:ℝ) * (12*((m:ℝ)/K)^2 * varD W N K ^ K) := by
  have kp : 0 < K := by omega
  have ka : 0 < 1 + 3*varA K := by have := varA_nonneg K; positivity
  let ε := ((m:ℝ)/K)^2 / (1 + 3*varA K)^K
  have ep : 0 < ε := by unfold ε; positivity
  refine ⟨ε,ep,?_⟩
  filter_upwards [pair_mass_upper, eventually_gt_atTop 1,
    ((tendsto_rpow_atTop (show (0:ℝ)<0.03 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ε⁻¹)] with N hN hn hg
  intro W hw sb hv
  have hp : (1:ℝ) < N := by exact_mod_cast hn
  have hp' : (0:ℝ) < N := by linarith
  have hd := hv.posD
  have ms := pair_mass_one W N hn
  have ma : mass W N ≤ (1 + 3*varA K) * varD W N K :=
    by nlinarith only [hN W hw sb,hv.lower,hd, hv.posB]
  have scale : ε * mass W N ^ K ≤ ((m:ℝ)/K)^2 * varD W N K ^ K := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ma K) ep.le)
    rw [mul_pow]
    unfold ε
    apply le_of_eq
    field_simp
  have sm : (N:ℝ)^(0.96:ℝ) ≤ (N:ℝ)/W * (ε * mass W N ^ K) := by
    have ge : ε⁻¹ ≤ (N:ℝ)^(0.03:ℝ) := hg
    have bound := mul_le_mul_of_nonneg_left sb (show 0 ≤ (N:ℝ)^(0.96:ℝ) by positivity)
    rw [← Real.rpow_add hp'] at bound
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine le_trans bound ?_
    have ee : 1 ≤ (N:ℝ)^(0.03:ℝ)*ε := (inv_le_iff_one_le_mul₀ ep).mp ge
    calc
      _ ≤ (N:ℝ)^(0.96+0.01:ℝ) * ((N:ℝ)^(0.03:ℝ)*ε) := le_mul_of_one_le_right (by positivity) ee
      _ = (N:ℝ)*ε := by rw [← mul_assoc,← Real.rpow_add hp']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ep.le (one_le_pow₀ ms)) hp'.le
  nlinarith only [sm, mul_le_mul_of_nonneg_left scale (show 0 ≤ (N:ℝ)/W by positivity),
    show 0 ≤ (N:ℝ)/W * (((m:ℝ)/K)^2 * varD W N K ^ K) by positivity]
#print axioms pair_scale_error
end
end Gaps.Sieve
