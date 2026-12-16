import Q484.Upper.PowerApprox
import Q484.Smooth.GridCard
import Q484.Smooth.SliceWord

namespace Q484.Upper
open Q484.Smooth
noncomputable section

def selectionExponent (U : ℕ) (W : ℝ) : ℝ :=
  (U:ℝ) + W + ((U:ℝ)*U + U + W*U) + W

def selectionC (U : ℕ) (W : ℝ) : ℝ := (2:ℝ) ^ selectionExponent U W
def selectionLoss (U : ℕ) (W : ℝ) : ℝ := 2*(U:ℝ) + selectionExponent U W

private theorem selectionCard {n d U : ℕ} (hn : n ≤ U)
    (hd : 2^n * d ≤ 2^(U/2)) :
    Fintype.card (Entry n d) ≤ 2^(2*U) := by
  calc
    Fintype.card (Entry n d) = 2^n * (2^n * d)^2 := by
      simp only [Entry, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      ring
    _ ≤ 2^U * (2^(U/2))^2 := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn) (Nat.pow_le_pow_left hd _)
    _ ≤ 2^(2*U) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem selectionPow {n U : ℕ} {r W : ℝ} (hn : n ≤ U)
    (hw : 0 ≤ W) (hr : 0 ≤ r) (hr' : r ≤ (2:ℝ)^W) :
    r^n ≤ (2:ℝ)^(W*(U:ℝ)) := by
  refine (pow_le_pow_left₀ hr hr' n).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hw)

set_option maxHeartbeats 1000000 in
theorem selectionBudget {H m N s d U : ℕ} {X : Type} [Fintype X] {W R P δ prec : ℝ}
    (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s) (data : Fin d ≃ sliceData H m N s)
    (hX : Fintype.card X ≤ 2^(U/2))
    (hdata : 2^(m*s)*Fintype.card (sliceData H m N s) ≤ 2^(U/2))
    (hlen : m*s ≤ U) (hW : 0 ≤ W) (hr : 0 ≤ R) (hp : 0 ≤ P)
    (hR : R ≤ (2:ℝ)^W) (hP : P ≤ (2:ℝ)^W)
    (hδ : δ ≤ (2:ℝ)^(-prec-selectionLoss U W)) :
    0 ≤ selectionC U W ∧
    (∀ j, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ ((word ∘ w) j).length * (((word ∘ w) j).length + 1 : ℕ) *
        R ^ ((word ∘ w) j).length) * P ≤ selectionC U W) ∧
    (Fintype.card (Entry (m*s) d) : ℝ) * selectionC U W ≤ (2:ℝ)^selectionLoss U W ∧
    δ * (2:ℝ)^selectionLoss U W ≤ (2:ℝ)^(-prec) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hc : 0 ≤ selectionC U W := (Real.rpow_pos_of_pos h2 _).le
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro j
    simp only [Function.comp_apply, word_length]
    have hx : (Fintype.card X : ℝ) ≤ (2:ℝ)^(U:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hX.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2))
    have hl : ((m*s+1 : ℕ) : ℝ) ≤ (2:ℝ)^(U:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (show m*s+1 ≤ 2^U by have := Nat.lt_two_pow_self (n := U); omega)
    have hx' := selectionPow hlen (Nat.cast_nonneg U) (Nat.cast_nonneg _) hx
    have hr' := selectionPow hlen hW hr hR
    unfold selectionC selectionExponent
    simp only [Real.rpow_add h2]
    gcongr
  · rw [← Fintype.card_congr data, Fintype.card_fin] at hdata
    have hcard : (Fintype.card (Entry (m*s) d) : ℝ) ≤ (2:ℝ)^(2*(U:ℝ)) := by
      rw [show 2*(U:ℝ) = ((2*U:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast selectionCard hlen hdata
    unfold selectionLoss
    rw [Real.rpow_add h2]
    exact mul_le_mul_of_nonneg_right hcard hc
  · refine (mul_le_mul_of_nonneg_right hδ (Real.rpow_pos_of_pos h2 _).le).trans ?_
    rw [← Real.rpow_add h2, sub_add_cancel]

end
end Q484.Upper
