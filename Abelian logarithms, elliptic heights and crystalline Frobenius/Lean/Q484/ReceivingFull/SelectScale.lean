import Q484.ReceivingFull.Absorb
import Q484.ReceivingFull.DiscBudget

namespace Q484.ReceivingFull
open Q484.Local

theorem selection_terms (g t : ℕ) {Y H₀ G c height logN point : ℝ}
    (hy : 100 ≤ Y) (ht : (t:ℝ) ≤ Y) (hh : H₀ ≤ Y) (hg : G ≤ Y)
    (hc : c ≤ Y) (hc₀ : 0 ≤ c) (he : height ≤ Y)
    (hl : logN ≤ Y) (hl₀ : 0 ≤ logN) (hp : point ≤ Y) :
    let B := H₀ * (1 + logN) + c * (t.choose (g+1) : ℝ) * G + logN
    point + logN ≤ Y^(g+5) ∧ B + height * logN ≤ Y^(g+5) ∧
    height * logN ≤ Y^(g+5) := by
  intro B
  have hy₁ : 1 ≤ Y := by linarith
  have hy₀ := zero_le_one.trans hy₁
  have hc₁ : (t.choose (g+1):ℝ) ≤ Y^(g+1) := by
    have hh' : t.choose (g+1) ≤ t^(g+1) := Nat.choose_le_pow _ _
    exact (show (t.choose (g+1):ℝ) ≤ (t:ℝ)^(g+1) by exact_mod_cast hh').trans
      (pow_le_pow_left₀ (by positivity) ht _)
  have h₁ : c * (t.choose (g+1):ℝ) * G ≤ Y^(g+3) := by
    refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ c * (t.choose (g+1):ℝ))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hc hc₁ (by positivity) hy₀) hy₀).trans_eq ?_
    rw [show g+3 = g+1+1+1 by omega, pow_succ Y (g+1+1), pow_succ Y (g+1)]
    ring
  have h₂ : H₀ * (1 + logN) ≤ Y * (1+Y) :=
    mul_le_mul hh (add_le_add_right hl 1) (by positivity) hy₀
  have h₃ := mul_le_mul he hl hl₀ hy₀
  have h₄ : Y^2 ≤ Y^(g+3) := pow_le_pow_right₀ hy₁ (by omega)
  have h₅ : Y ≤ Y^2 := by nlinarith
  have h₆ : 100 * Y^(g+3) ≤ Y^(g+5) := by
    have h₇ : 100 ≤ Y^2 := hy.trans h₅
    rw [show g+5 = g+3+2 by omega, pow_add Y (g+3) 2, mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  unfold B
  constructor
  · linarith only [hp,hl,hy,h₅,h₄,h₆]
  · constructor
    · linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hl,hy]
    · linarith only [h₃,h₄,h₅,h₆,hy]

theorem disc_small {radius δ P Y : ℝ} {bits deg order : ℕ}
    (hδ : 0 < δ) (hd : δ ≤ 1) (hp : 1 ≤ P)
    (hc : 6 * discCutoffCost radius δ ≤ Y)
    (hbits : (bits:ℝ) ≤ P) (hdeg : (deg:ℝ) ≤ P) (hord : (order:ℝ) ≤ P) :
    let cut := discCutoff bits deg order radius δ (2*P)
    let Hrecv := (bits:ℝ)*Real.log 2 + (deg:ℝ)*Real.log (max 1 radius) +
      ((cut+order:ℕ):ℝ)*Real.log (1/δ)
    (cut:ℝ) ≤ P*Y ∧ Hrecv ≤ P*Y ∧
      discCutoffCost radius δ * ((bits:ℝ)+deg+order+2*P+1) ≤ P*Y := by
  intro cut Hrecv
  have hp₀ := zero_le_one.trans hp
  have h := discCutDegreeBudget bits deg order radius δ P hδ hd hp₀
  have h' : discCutoffCost radius δ * ((bits:ℝ)+deg+order+2*P+1) ≤ P*Y := by
    refine (mul_le_mul_of_nonneg_left
      (by linarith : (bits:ℝ)+deg+order+2*P+1 ≤ 6*P)
      (discCutoffCost_nonneg radius δ hδ hd)).trans ?_
    exact le_trans (le_of_eq (by ring : discCutoffCost radius δ * (6*P) =
      P*(6*discCutoffCost radius δ))) (mul_le_mul_of_nonneg_left hc hp₀)
  exact ⟨h.1.trans h',h.2.2.trans h',h'⟩

#print axioms selection_terms
#print axioms disc_small
end Q484.ReceivingFull


