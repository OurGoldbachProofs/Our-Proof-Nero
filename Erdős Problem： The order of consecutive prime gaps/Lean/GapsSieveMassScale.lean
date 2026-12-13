import GapsSieveHarmonic
import GapsSieveCRTCombine
import GapsSieveVarAPI
open Finset Filter
namespace Gaps.Sieve
theorem varD_one (K W N : ℕ) (hN : 1 < N) : 1 ≤ varD W N K := by
  have hmem : 1 ∈ support W ⌊(N:ℝ)^(1/20:ℝ)⌋₊ := by
    have a : (1:ℝ) ≤ (N:ℝ)^(1/20:ℝ) := Real.one_le_rpow
      (by exact_mod_cast hN.le) (by norm_num)
    have b : 1 ≤ ⌊(N:ℝ)^(1/20:ℝ)⌋₊ := Nat.le_floor (by simpa using a)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,b⟩,by simp⟩
  unfold varD weightedMass
  apply le_trans _ (single_le_sum (fun d _ => by positivity) hmem)
  simp [varG]

theorem mass_scale (K A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ Real.log N ^ A → VarEstimates K N W →
      mass W N ≤ (3*varA K)*varD W N K ∧ 1 ≤ varD W N K ∧
      (N:ℝ)^(0.96:ℝ) ≤ 0.005*(N/(W:ℝ)) := by
  have lt : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [harmonic_asymp (s := 1) (C := 1) (ε := 1) zero_le_one one_pos,
    crt_log_pow (A+1) (δ := 0.04) (by norm_num),
    lt.eventually (eventually_ge_atTop 200), eventually_gt_atTop 1] with N h c hl hn
  intro W hw hb hv
  have hp : (1:ℝ) < N := by exact_mod_cast hn
  have ht := Nat.totient_pos.mpr hw
  have a : (W:ℝ) * 200 ≤ (N:ℝ)^(0.04:ℝ) := by
    apply le_trans _ c
    rw [pow_succ]
    exact mul_le_mul (hb.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (by linarith) _))
      (by linarith) (by norm_num) (by positivity)
  have b : (W:ℝ) ≤ (N:ℝ)^(1:ℝ) := le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) W] :
    (W:ℝ) ≤ (N:ℝ)^(0.04:ℝ)) (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num))
  refine ⟨?_,varD_one _ _ _ hn,?_⟩
  · have u := (h W hw b).2
    rw [Real.rpow_one,Nat.floor_natCast] at u
    have v : mass W N ≤ 2*varB W N := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < W / (W.totient:ℝ) by positivity)
      convert u using 1
      unfold varB
      field_simp
      ring
    linarith [hv.lower, hv.posB]
  · have u := mul_le_mul_of_nonneg_left a (show 0 ≤ (N:ℝ)^(0.96:ℝ) by positivity)
    rw [← Real.rpow_add (by linarith : (0:ℝ) < N), show (0.96:ℝ)+0.04 = 1 by norm_num,
      Real.rpow_one] at u
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < W)]
    linarith
#print axioms mass_scale
end Gaps.Sieve
