import Q484.Tensor.PhysicalTerms

namespace Q484.Tensor

theorem adaptive_height {X Y count n bits U : ℕ} {W W₁ bound B : ℝ}
    (hX : X ≤ 2^(U/2)) (hY : Y ≤ 2^(U^2))
    (hc : count ≤ 2^U) (hn : n ≤ U)
    (hb : bound ≤ (2:ℝ)^W₁) (h₀ : 0 ≤ B) (hB : B ≤ (2:ℝ)^W)
    (hW : 1 ≤ W) (hWW : W ≤ W₁)
    (hsize : ((U+3+U^2+2*(U^2+⌈W⌉₊)*U : ℕ) : ℝ) ≤ W₁) :
    1 ≤ W₁ ∧ (X : ℝ) ≤ (2:ℝ)^W₁ ∧ bound ≤ (2:ℝ)^W₁ ∧ W ≤ W₁ ∧
    (let Z := max 1 (((Y : ℝ)*B)^n)
     (count : ℝ)*((1+2/(2:ℝ)^bits)*((Y : ℝ)*2*Z))*Z ≤ (2:ℝ)^W₁) ∧
    (2:ℝ)^W+1 ≤ 2^(⌈W⌉₊+1) := by
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  refine ⟨hW.trans hWW, ?_, hb,
    hWW, ?_, physical_array_bound (zero_le_one.trans hW)⟩
  · have hx : (X:ℝ) ≤ 2^(U/2) := by exact_mod_cast hX
    rw [← Real.rpow_natCast] at hx
    apply hx.trans
    apply Real.rpow_le_rpow_of_exponent_le htwo
    exact le_trans (Nat.cast_le.mpr (by omega)) hsize
  · have ha := hB.trans (Real.rpow_le_rpow_of_exponent_le htwo (Nat.le_ceil W))
    rw [Real.rpow_natCast] at ha
    apply physical_term_bound hY hc h₀ ha
    exact le_trans (Nat.cast_le.mpr (by gcongr)) hsize

end Q484.Tensor
