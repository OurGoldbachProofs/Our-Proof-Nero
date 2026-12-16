import Q484.AddChange.LetterEnvelope
import Q484.PositiveSection.LetterLog
import Q484.PositiveSection.LetterBitsUpper
import Q484.PositiveSection.LetterGeom

namespace Q484.PositiveSection
open Q484.AddChange
set_option maxHeartbeats 1600000

theorem letterCostBound (d k w a b n m₀ u : ℕ) {H M₁ A F : ℝ}
    (hH : 0 ≤ H) (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M J N : ℕ) (R δ : ℝ), 1 ≤ R → 0 < N → 0 ≤ δ → δ ≤ F * M →
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    letterCost bits D a b J n k m₀ (Real.exp (A*M)) δ (1/R^u) M₁
      (H*(1+Real.log N)+Real.log N) (H*(1+Real.log N)) ≤
      C * ((M:ℝ)+J+1) * (R + Real.log N + Real.log ((J:ℝ)+1) + 1) := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hM' : 0 ≤ Real.log (2 * M₁) := Real.log_nonneg (by linarith)
  let L := (d:ℝ)*(k+3*w)+3
  have hL : 0 ≤ L := by unfold L; positivity
  let C := L*Real.log 2 + ((d:ℝ)+a)*(H+1) + b + 1 +
    (Real.log 4 + k*(d:ℝ) + A + F + d*(Real.log 2 + n*Real.log 2) +
    (u + Real.log (2*M₁) + m₀*Real.log 2) + ((d:ℝ)+m₀)*H)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro M J N R δ hR hN hδ hδ' D bits
  let X := (M:ℝ)+J+1
  let Y := R + Real.log N + Real.log ((J:ℝ)+1) + 1
  have hn := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hj := Real.log_nonneg (show (1:ℝ) ≤ (J:ℝ)+1 by simp)
  have hX : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) J]
  have hY : 1 ≤ Y := by unfold Y; linarith
  have hx := zero_le_one.trans hX
  have hy := zero_le_one.trans hY
  have hxy := one_le_mul_of_one_le_of_one_le hX hY
  have hMX : (M:ℝ)+1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hJX : (J:ℝ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hRY : R ≤ Y := by unfold Y; linarith
  have hNY : 1 + Real.log N ≤ Y := by unfold Y; linarith
  have hJY : Real.log ((J:ℝ)+1) ≤ Y := by unfold Y; linarith
  have hDX : (D:ℝ) ≤ d*X := by
    unfold D
    push_cast
    exact mul_le_mul_of_nonneg_left hMX (by positivity)
  have hxt : X ≤ X*Y := le_mul_of_one_le_right hx hY
  have hdt := hDX.trans (mul_le_mul_of_nonneg_left hxt (Nat.cast_nonneg _))
  have hmt : (M:ℝ) ≤ X*Y := by linarith
  have hjt := hJX.trans hxt
  have hbits : (bits:ℝ) * Real.log 2 ≤ L*X*Y*Real.log 2 := by
    have hbits' : (bits:ℝ) ≤ L * ((M:ℝ)+1) * R := letterBitsLinear d k w M hR
    exact mul_le_mul_of_nonneg_right (hbits'.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hMX hL) hRY (zero_le_one.trans hR) (by positivity))) h2
  have hfin := mul_le_mul (show (D:ℝ) + a*(J:ℝ) ≤ ((d:ℝ)+a)*X by
      rw [add_mul]; exact add_le_add hDX (mul_le_mul_of_nonneg_left hJX (by positivity)))
    (show H*(1+Real.log N)+Real.log N ≤ (H+1)*Y by
      rw [add_mul, one_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hNY hH) (by linarith))
    (by positivity) (by positivity)
  obtain ⟨hr,hb,hj'⟩ := letterGeom u b J hR
  have hB := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) J)
  have hB' := mul_le_mul_of_nonneg_right hjt (Nat.cast_nonneg (α := ℝ) b)
  have hJ := (mul_le_mul_of_nonneg_left (hj'.trans hJY) (Nat.cast_nonneg (α := ℝ) J)).trans
    (mul_le_mul_of_nonneg_right hJX hy)
  have hlog := letterLog D k bits (mul_nonneg hA (Nat.cast_nonneg M)) hδ
  have hlog' := mul_le_mul_of_nonneg_left hxy h4
  have hk := mul_le_mul_of_nonneg_left hdt (Nat.cast_nonneg (α := ℝ) k)
  have ha := mul_le_mul_of_nonneg_left hmt hA
  have hf := hδ'.trans (mul_le_mul_of_nonneg_left hmt hF)
  have hd := mul_le_mul_of_nonneg_right hdt
    (show 0 ≤ Real.log 2 + n * Real.log 2 by positivity)
  have hu := mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_left hRY (Nat.cast_nonneg _))) (Nat.cast_nonneg (α := ℝ) J)
  have hu' := mul_le_mul_of_nonneg_right hJX (show 0 ≤ u*Y by positivity)
  have hM'' := mul_le_mul_of_nonneg_right hjt hM'
  have hm := mul_le_mul_of_nonneg_right hjt (show 0 ≤ m₀*Real.log 2 by positivity)
  have har := mul_le_mul (show (D:ℝ) + J*(m₀:ℝ) ≤ ((d:ℝ)+m₀)*X by
      rw [add_mul, mul_comm (J:ℝ)]; exact add_le_add hDX (mul_le_mul_of_nonneg_left hJX (by positivity)))
    (mul_le_mul_of_nonneg_left hNY hH) (by positivity) (by positivity)
  change _ ≤ C * X * Y
  unfold letterCost letterArchCost C
  linarith only [hbits,hfin,hB,hB',hJ,hlog,hlog',hk,ha,hf,hd,hu,hu',hM'',hm,har]

end Q484.PositiveSection

