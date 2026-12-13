import GapsSieveHarmMath
import GapsSieveHarmMarkov
import GapsSieveHarmSmooth
import GapsSieveHarmPart
import GapsSieveHarmBounds
import GapsSieveHarmCost
import GapsSieveHarmLog
open Finset Filter
namespace Gaps.Sieve

theorem harmonic_asymp {s C ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
      s*Real.log N ≤ ((W:ℝ)/W.totient) * mass W ⌊(N:ℝ)^s⌋₊ ∧
      ((W:ℝ)/W.totient) * mass W ⌊(N:ℝ)^s⌋₊ ≤ (s+ε)*Real.log N := by
  let r := ε / 2 / (s+ε)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : 0 < 1-r := sub_pos.mpr (by
    unfold r
    apply (div_lt_iff₀ (by positivity : 0 < s+ε)).mpr
    linarith)
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_cost (s+C) (r*(ε/4)) (by positivity),
    h.eventually (eventually_ge_atTop (4/ε)), eventually_gt_atTop 1] with N cost hn hN
  intro W hw hW
  have hp : 1 < (N:ℝ) := by exact_mod_cast hN
  let X := ⌊(N:ℝ)^s⌋₊
  let T := ⌊(N:ℝ)^(s+ε/4)⌋₊
  have xt : X ≤ T := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith : s ≤ s+ε/4))
  have hsums := partition_sum hw xt
  have lt : 0 < Real.log N := Real.log_pos hp
  have cmp : ∀ d ∈ support W X,
      (1-r)*(((d*W:ℕ):ℝ)/(d*W).totient) ≤ smoothCut (d*W) d T ∧
      smoothCut (d*W) d T ≤ (((d*W:ℕ):ℝ)/(d*W).totient) := by
    intro d hd
    obtain ⟨pos,bd⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have ne : d*W ≠ 0 := Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp pos) hw.ne'
    have maxD : ((d*W:ℕ):ℝ) ≤ (N:ℝ)^(s+C) := by
      rw [Nat.cast_mul, Real.rpow_add (by positivity : 0 < (N:ℝ))]
      exact mul_le_mul ((Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^s)).mp bd) hW
        (by positivity) (by positivity)
    apply smooth_markov pos (by positivity : 0 < ε/4 * Real.log N)
      (smooth_large hN bd) (smooth_hasSum ne)
    intro u
    apply le_trans (smooth_log_le ne u)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_assoc]
    exact cost _ ne maxD
  rw [← scaled_mass]
  constructor
  · refine le_trans (harmonic_bounds hs hN.le).1 (le_trans hsums.1 ?_)
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (cmp d hd).2 (by positivity)
  · apply le_of_mul_le_mul_left _ hr1
    rw [Finset.mul_sum]
    refine le_trans ?_ (le_trans hsums.2 (le_trans (harmonic_bounds (show 0 ≤ s+ε/4 by positivity) hN.le).2 ?_))
    · apply Finset.sum_le_sum
      intro d hd
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cmp d hd).1 (by positivity)
    · have eq : r*(s+ε) = ε/2 := div_mul_cancel₀ _ (by positivity : s+ε ≠ 0)
      change 4/ε ≤ Real.log N at hn
      have hh := (div_le_iff₀ he).mp hn
      linarith [congrArg (fun x : ℝ => x * Real.log N) eq]
#print axioms harmonic_asymp
end Gaps.Sieve
