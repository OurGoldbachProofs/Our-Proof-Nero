import Q484.Scales.PhysicalDefs
import Q484.Tensor.PhysicalTerms

namespace Q484.Scales

theorem physical_round {m : ℕ} {P W W₁ : ℝ} (hm : 1024 ≤ m) (hp : 0 ≤ P)
    (hP : P ≤ (m : ℝ)^2) (hw : 0 ≤ W) (hle : W ≤ W₁) (hW : W₁ ≤ (m : ℝ)^2) :
    6 * W₁ ≤ (physicalK P W₁ : ℝ) ∧ P / 3 ≤ (physicalK P W₁ : ℝ) ∧
    (2 : ℝ)^W + 1 ≤ 2^(physicalW W) ∧ physicalK P W₁ ≤ m^3 ∧ physicalW W ≤ m^3 := by
  have hcp : ⌈P⌉₊ ≤ m^2 := Nat.ceil_le.mpr (by simpa using hP)
  have hcw : ⌈W⌉₊ ≤ m^2 := Nat.ceil_le.mpr (by simpa using hle.trans hW)
  have hcw₁ : ⌈W₁⌉₊ ≤ m^2 := Nat.ceil_le.mpr (by simpa using hW)
  have hsq : 1 ≤ m^2 := one_le_pow₀ (by omega)
  have hc : 7 * m^2 ≤ m^3 := by
    rw [show m^3 = m * m^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, Q484.Tensor.physical_array_bound hw, ?_, ?_⟩
  · unfold physicalK
    push_cast
    linarith [Nat.le_ceil W₁, Nat.cast_nonneg (α := ℝ) ⌈P⌉₊]
  · unfold physicalK
    push_cast
    linarith [Nat.le_ceil P, Nat.cast_nonneg (α := ℝ) ⌈W₁⌉₊]
  · unfold physicalK
    omega
  · unfold physicalW
    omega

end Q484.Scales
