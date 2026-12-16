import Q484.ReceivingFull.TrueBlock
import Q484.PositiveSection.ZeroQEnvelope

namespace Q484.ReceivingFull
open Q484.PositiveSection Q484.Local NumberField MvPolynomial

theorem extracted_bounds {F V U : Type} [Field F] [NumberField F]
    (q : U → MvPolynomial V F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (B : ℝ) (hB : 0 ≤ B) (r₀ : U → ℝ) (r : ℝ) (hr₀ : ∀ u, r₀ u ≤ r)
    (ha : ∀ (τ : F →+* ℂ) u m, ‖τ ((q u).coeff m)‖ ≤ B * Real.exp (r₀ u) + 2 / (2:ℝ)^(bits u)) :
    let Hq := bitsMax * Real.log 2 + Real.log (max 1 (B * Real.exp r + 2))
    jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) Hq ∧
    ∀ (τ : F →+* ℂ) u m, ‖τ ((q u).coeff m)‖ ≤ Real.exp Hq := by
  intro Hq
  refine ⟨zeroQEnvelope q bits bitsMax root hr hb hden B hB r₀ r hr₀ (fun u τ => ha τ u), ?_⟩
  intro τ u m
  refine (ha τ u m).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr₀ u)) hB
  have h₂ : 2 / (2:ℝ)^(bits u) ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ((add_le_add h₁ h₂).trans (le_max_right 1 _)).trans ?_
  have h₃ : 0 ≤ (bitsMax:ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le
  unfold Hq
  rw [Real.exp_add, Real.exp_log (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp h₃)

theorem marked_rank {I F : Type} [Field F] [Fintype I] [DecidableEq I]
    (U : Matrix I I F) (R : ℝ) (cc : ℕ) (hR : 1 ≤ R)
    (h : ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card I : ℝ) * (2 * (cc:ℝ))) :
    (1-U).rank * ⌊R^20⌋₊ ≤ Fintype.card I * (2*cc) := by
  have h₁ : (⌊R^20⌋₊:ℝ) ≤ R^31 :=
    (Nat.floor_le (by positivity : 0 ≤ R^20)).trans
      (pow_le_pow_right₀ hR (by decide : (20:ℕ) ≤ 31))
  exact_mod_cast (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (1-U).rank)).trans h

#print axioms marked_rank
#print axioms extracted_bounds
end Q484.ReceivingFull

