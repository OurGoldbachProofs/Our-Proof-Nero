import LebNearPhaseBound
open Real
namespace Leb
noncomputable def phaseK (A : ℝ) := 64 * (Real.log (4*A) + 10)
theorem phaseK_ge {A : ℝ} (ha : 1 ≤ A) : 1 ≤ phaseK A := by
  unfold phaseK
  linarith [Real.log_nonneg (show 1 ≤ 4*A by linarith)]
theorem phase_num_small {A L s : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ L) (hs : s < 3/4) :
    8 * (Real.log (4*A) + Real.log L + 2*Real.log (1/(1-s))) / (1-s) ≤ phaseK A * Real.sqrt L := by
  have t := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one] at t
  have a := Real.log_nonneg (show 1 ≤ 4*A by linarith)
  have p : 0 < 1-s := by linarith
  have j := Real.log_le_sub_one_of_pos (show 0 < 1/(1-s) by positivity)
  have m : 1/(1-s) ≤ 4 := (div_le_iff₀ p).mpr (by linarith)
  apply (div_le_iff₀ p).mpr
  have k := phaseK_ge ha
  have u := mul_le_mul_of_nonneg_left (show (1:ℝ)/4 ≤ 1-s by linarith)
    (show 0 ≤ phaseK A * Real.sqrt L by nlinarith)
  refine le_trans ?_ u
  unfold phaseK
  nlinarith [phase_log_sqrt hl,mul_nonneg a (sub_nonneg.mpr t)]
theorem phase_num_large {A : ℝ} {n : ℕ} {s : ℝ} (ha : 1 ≤ A)
    (hl : 1 ≤ Real.log n) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    8 * (Real.log (4*A) + Real.log (Real.log n) + 2*Real.log (1/(1-s))) / (1-s) ≤
      phaseK A * phaseMajorant n s / (1-s) := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.2.le)
  have a := Real.log_nonneg (show 1 ≤ 4*A by linarith)
  have t := phaseMajorant_ge_log n hs
  have k := mul_nonneg a (sub_nonneg.mpr (hl.trans t))
  unfold phaseK
  unfold phaseMajorant at *
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)]
end Leb
