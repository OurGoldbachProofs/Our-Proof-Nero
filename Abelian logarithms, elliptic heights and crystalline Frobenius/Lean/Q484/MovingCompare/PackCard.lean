import Mathlib

namespace Q484.MovingCompare
open Real

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem pack_card {s d U A I H ρ L : ℕ}
    (ha : 0 < A) (hi : 0 < I) (hh : 0 < H) (hd : 0 < d)
    (hu : 2 ≤ U) (hdl : d ≤ 2^L) (hnl : 3*s+2*L ≤ 2*U)
    (vol : (A : ℝ)*I*H ≤ 2^s*d*(1+1/(U : ℝ)^200))
    (gain : 7 * log 2 + 600 * log U ≤
      (s : ℝ)*log 2 - log A - 2*log H)
    (rank : (ρ : ℝ) ≤ (A : ℝ)*I*H*((U : ℝ)^500)⁻¹) :
    A * I ≤ 2^U ∧ ((A*I*H : ℕ) : ℝ) ≤ (2 : ℝ)^U ∧
    (ρ : ℝ) ≤ (2 : ℝ)^U ∧ log d / log 2 ≤ (U : ℝ) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from ha)
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hh)
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hs : 0 < s := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero] at gain
    linarith only [gain, h2, log_nonneg hA, log_nonneg hH, log_nonneg hU]
  have hL : (d : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hdl
  have hprod : (A : ℝ)*I*H ≤ (2 : ℝ)^U := by
    refine vol.trans ?_
    have hv : 1 + 1 / (U : ℝ)^200 ≤ 2 := by
      linarith only [div_le_self zero_le_one (one_le_pow₀ hU (n := 200))]
    calc
      _ ≤ (2 : ℝ)^s * 2^L * 2 := by gcongr
      _ = (2 : ℝ)^(s+L+1) := by rw [pow_succ, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, by exact_mod_cast hprod, ?_, ?_⟩
  · have h := (le_mul_of_one_le_right (by positivity : 0 ≤ (A : ℝ)*I) hH).trans hprod
    exact_mod_cast h
  · have hv : ((U : ℝ)^500)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU)
    exact rank.trans ((mul_le_of_le_one_right (by positivity) hv).trans hprod)
  · have hl := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hl
    exact ((div_le_iff₀ h2).mpr hl).trans (by exact_mod_cast (show L ≤ U by omega))

end Q484.MovingCompare
