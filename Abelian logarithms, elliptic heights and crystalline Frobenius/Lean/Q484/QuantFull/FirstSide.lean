import Q484.QuantFull.SectionSide
import Q484.Stopping.Saturated

namespace Q484.Quant.QuantitativeInput
open Q484.Main Q484.Readout Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)

private theorem first_cost (d a m bits : ℕ) (ham : a + m = d) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B) :
    (a.factorial : ℝ) * ((2^bits : ℕ) : ℝ)^a * m ≤
      Real.exp (((d.factorial : ℝ) + d + B + 1) * (1 + (bits : ℝ))) := by
  have hf := Nat.factorial_pos a
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have ha : (a.factorial : ℝ) ≤ (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show a ≤ d by omega)
  have hm' : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show m ≤ d by omega)
  have hd : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show a ≤ d by omega)
  have hl : (bits : ℝ) * Real.log 2 ≤ (bits : ℝ) := by
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
  have hmul := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) a)).trans
    (mul_le_mul_of_nonneg_right
      (show (a : ℝ) ≤ (d.factorial : ℝ) + d + B + 1 by
        linarith [Nat.cast_nonneg (α := ℝ) d.factorial]) (Nat.cast_nonneg _))
  rw [mul_add, mul_one]
  linarith only [ha, hm', hmul, hB,
    Real.log_le_sub_one_of_pos (show 0 < (a.factorial : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) by positivity)]

set_option maxHeartbeats 1200000 in
/-- The first lattice uses only the row budget, before the moving cut. -/
theorem first_side (bits : ℕ) (F : Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ))
    (hF : ∀ f ∈ F, ∀ w, (f w).natAbs ≤ 2^bits)
    (hpos : 0 < Module.finrank ℤ (integralSolutions F)) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : Module.Basis (Fin m) ℤ (rationalLattice (equationSpace ℚ F)),
      ∀ i, ‖(b i).val‖ ≤ Real.exp (x.sectionCost * (1 + (bits : ℝ))) := by
  rw [rationalLattice_equations]
  obtain ⟨a,m,ham,b,hb⟩ := saturatedBasis F _ _ (integralSolutions_iff F) hF
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hpos
  refine ⟨m,hpos,b,?_⟩
  intro i
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro w
  rw [Int.norm_eq_abs]
  apply le_trans _ (first_cost _ a m bits ham hpos x.B x.hB)
  exact_mod_cast hb i w

end Q484.Quant.QuantitativeInput
