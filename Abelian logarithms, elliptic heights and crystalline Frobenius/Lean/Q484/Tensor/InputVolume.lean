import Mathlib

namespace Q484.Tensor
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem three_overheads {U : ℕ} (hu : 2 ≤ U) :
    (1 + 1/(U:ℝ)^300)^3 ≤ 1 + 1/(U:ℝ)^200 := by
  have hu' : (2:ℝ) ≤ U := by exact_mod_cast hu
  have h₁ : (1:ℝ) ≤ U := by linarith
  have h₇ : (7:ℝ) ≤ (U:ℝ)^100 := by
    calc
      _ ≤ (2:ℝ)^3 := by norm_num
      _ ≤ (U:ℝ)^3 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  have hpos : 0 < (U:ℝ) := by linarith
  let ε := 1 / (U:ℝ)^300
  have he : 0 ≤ ε := by unfold ε; positivity
  have he' : ε ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ h₁)
  calc
    _ = 1 + ε * (3 + ε * (3 + ε)) := by change (1+ε)^3 = _; ring
    _ ≤ 1 + ε * (3 + 1 * (3 + 1)) := by gcongr
    _ ≤ 1 + ε * (U:ℝ)^100 := by gcongr; linarith
    _ = _ := by
      unfold ε
      rw [show 300 = 200 + 100 by decide, pow_add]
      field_simp

theorem packed_input_volume {X A I Y U H N m s d : ℕ} (hu : 2 ≤ U)
    (hX : X ≤ 2^(U/2)) (hy : 0 < Y)
    (htile : ((A*I*Y:ℕ):ℝ) ≤ (1+1/(U:ℝ)^300)*X)
    (hlabel : (X:ℝ) ≤ H*(N:ℝ)^m*(1+1/(U:ℝ)^300))
    (hslice : (H:ℝ)*(N:ℝ)^m ≤ (2:ℝ)^(m*s)*d*(1+1/(U:ℝ)^300)) :
    A*I ≤ 2^U ∧ A*I*Y ≤ 2^U ∧
    (A:ℝ)*I*Y ≤ 2^(m*s)*d*(1+1/(U:ℝ)^200) := by
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have he : 1+1/(U:ℝ)^300 ≤ 2 := by
    have hv : 1/(U:ℝ)^300 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hu')
    linarith
  have hcap : A*I*Y ≤ 2^U := by
    have h : A*I*Y ≤ 2*X := by
      exact_mod_cast htile.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    refine h.trans ((Nat.mul_le_mul_left 2 hX).trans ?_)
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(Nat.le_mul_of_pos_right _ hy).trans hcap,hcap,?_⟩
  push_cast at htile
  let f := 1+1/(U:ℝ)^300
  have hf : 0 ≤ f := by unfold f; positivity
  calc
    _ ≤ f*X := htile
    _ ≤ f*((H*(N:ℝ)^m)*f) := mul_le_mul_of_nonneg_left hlabel hf
    _ ≤ f*((2^(m*s)*d*f)*f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hslice hf) hf
    _ = (2:ℝ)^(m*s)*d*f^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (three_overheads hu) (by positivity)

end Q484.Tensor
