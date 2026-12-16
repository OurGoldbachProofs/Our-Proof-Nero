import Mathlib

namespace Q484.MovingCompare

theorem orbit_size_bits {U wave : ℕ} {W δ : ℝ}
    (hu : 1 ≤ U) (hw : 1 ≤ W) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : wave ≤ 2^U) (huw : (U:ℝ)+2 ≤ W) :
    let T := ⌈W⌉₊ + U + 1
    (wave:ℝ) * (δ + 2^W) ≤ 2^T ∧ (T:ℝ) ≤ 2*W ∧
      ∀ M P : ℕ, (M:ℝ) ≤ W → (P:ℝ) ≤ W →
        ((P+U+(2*U+2*M+T+1)+4 : ℕ):ℝ) ≤ 16*W := by
  intro T
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hT : (T:ℝ) ≤ 2*W := by
    unfold T
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ W by linarith)]
  refine ⟨?_, hT, ?_⟩
  · have hwave : (wave:ℝ) ≤ (2:ℝ)^U := by exact_mod_cast h
    have hb : (2:ℝ)^W ≤ (2:ℝ)^⌈W⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil W)
    have ha := hd'.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := ⌈W⌉₊))
    refine (mul_le_mul hwave (add_le_add ha hb) (by positivity) (by positivity)).trans ?_
    unfold T
    rw [pow_succ, pow_add]
    exact le_of_eq (by ring)
  · intro M P hm hp
    push_cast
    linarith

end Q484.MovingCompare
