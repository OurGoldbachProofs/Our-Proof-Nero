import Q484.Scales.Absorption
import Q484.Upper.SelectionBudget

namespace Q484.Scales
open Filter Q484.Upper

theorem PaperScale.coordinate_error {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i:ℝ)*smoothR (m i)^(C+1)
      let Q := precision a (m i) (D i)
      ∀ P n : ℕ, ∀ α δ : ℝ, 1 ≤ U → (U:ℝ) ≤ W → (P:ℝ) ≤ W → n ≤ U →
        α ≤ (2:ℝ)^(-2*Q) → δ ≤ (2:ℝ)^(-16*(U:ℝ)*W) →
        α ≤ (2:ℝ)^(-Q - selectionLoss U W - (((U/2:ℕ):ℝ)+1+W)*(n:ℝ)) ∧
        δ ≤ (2:ℝ)^(-((P+U+2:ℕ):ℝ) - (((U/2:ℕ):ℝ)+1+W)*(U:ℝ)) := by
  filter_upwards [h.absorb k 16 1 (C+1) (show 0 < 2*a by positivity)] with i hi
  intro U W Q P n α δ hu hw hp hn hα hδ
  rw [Real.rpow_one] at hi
  have hq : 16*(U:ℝ)*W ≤ Q := by
    unfold Q precision W U
    convert mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (m i)) using 1
    ring
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hhalf : ((U/2:ℕ):ℝ) ≤ U := by exact_mod_cast (show U/2 ≤ U by omega)
  have hw' : 1 ≤ W := hu'.trans hw
  have hwu : W ≤ (U:ℝ)*W := le_mul_of_one_le_left (by linarith) hu'
  have huu := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg U)
  have hterm : ((U/2:ℕ):ℝ)+1+W ≤ 3*W := by linarith
  have hmul : (((U/2:ℕ):ℝ)+1+W)*(U:ℝ) ≤ 3*W*U :=
    mul_le_mul_of_nonneg_right hterm (Nat.cast_nonneg _)
  have hn' : (n:ℝ) ≤ U := by exact_mod_cast hn
  have hmul' := mul_le_mul hterm hn' (Nat.cast_nonneg _) (by linarith)
  constructor
  · apply hα.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold selectionLoss selectionExponent
    linarith
  · apply hδ.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith

end Q484.Scales

