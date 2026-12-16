import Q484.Scales.TensorBudget
namespace Q484.Tensor
open Q484.Scales

theorem sampledRounding {U n Z P M D K : ℕ} {C : ℝ}
    (hwave : K ≤ 2^U) (hd : D ≤ 2^(U/2)) (hc : 0 ≤ C) (hlev : C ≤ (2:ℝ)^Z) :
    let B := (2:ℝ)^((U/2+Z+1)*n)
    let T := U+(U/2+Z+1)*n+1
    let bits := P+U+(2*U+2*M+T+1)+4
    let δ := 1/(2:ℝ)^(P+U+2)
    ((D:ℝ)*C+1)^n ≤ B ∧
    (K:ℝ)*(δ+(2/(2:ℝ)^bits)*B) ≤ 1/2^(P+1) ∧
    (K:ℝ)*(δ+B) ≤ 2^T := by
  intro B T bits δ
  constructor
  · unfold B
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ, pow_add]
    have h := mul_le_mul (show (D:ℝ) ≤ 2^(U/2) by exact_mod_cast hd) hlev hc (by positivity)
    have h1 : (1:ℝ) ≤ 2^(U/2+Z) := one_le_pow₀ (by norm_num)
    rw [pow_add] at h1
    linarith
  · exact grid_rounding (A := (U/2+Z+1)*n) (U := U) (P := P)
      (C := (K:ℝ)) (δ := δ) (B := B) (bits := bits) (by positivity)
      (by exact_mod_cast hwave) le_rfl le_rfl (by unfold bits T; omega)
end Q484.Tensor
