import Q484.Quant.FunctionalHeight

namespace Q484.Quant.QuantitativeInput
open Q484.Main Q484.Readout Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)

/-- The constant depends only on the ambient dimension and the fixed coefficient bound. -/
noncomputable def sectionCost : ℝ :=
  let d := Fintype.card (Fin (Fintype.card ι * r) → Letter ι)
  (d.factorial : ℝ) + d + x.B + 1

theorem sectionCost_pos : 0 < x.sectionCost := by
  have h := x.hB
  dsimp only [sectionCost]
  positivity

private theorem side_cost (d a m bits : ℕ) (ham : a + m = d) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B) :
    Real.log (a.factorial : ℝ) + Real.log (m : ℝ) +
        (((a-1 : ℕ) : ℝ) + 1) * Real.log ((2^bits : ℕ) : ℝ) + Real.log (B+1) ≤
      ((d.factorial : ℝ) + d + B + 1) * (1 + (bits : ℝ)) := by
  have ha : (a.factorial : ℝ) ≤ (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show a ≤ d by omega)
  have hm' : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show m ≤ d by omega)
  have hd : ((a-1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show a-1 ≤ d by omega)
  have hf := Nat.factorial_pos a
  have hl : Real.log ((2^bits : ℕ) : ℝ) ≤ (bits : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
  have hmul := (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ ((a-1 : ℕ) : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_right
        (show ((a-1 : ℕ) : ℝ) + 1 ≤ (d.factorial : ℝ) + d + B + 1 by
          linarith [Nat.cast_nonneg (α := ℝ) d.factorial]) (Nat.cast_nonneg _))
  rw [mul_add, mul_one]
  linarith only [ha, hm', hmul,
    Real.log_le_sub_one_of_pos (show 0 < (a.factorial : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (show 0 < B + 1 by positivity)]

/- The moving cut costs a single factor of the polynomial height, uniformly
in the row budget and the stage. -/
set_option maxHeartbeats 1200000 in
theorem section_side (n bits : ℕ) (F : Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ))
    (hF : ∀ f ∈ F, ∀ w, (f w).natAbs ≤ 2^bits) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (x.c n))
    V ≠ ⊥ → ∃ m : ℕ, 0 < m ∧ ∃ b : Module.Basis (Fin m) ℤ (rationalLattice V),
      ∀ i, ‖(b i).val‖ ≤ Real.exp
        (x.sectionCost * (1 + (bits : ℝ)) + Real.log (coeffHeight (x.f n))) := by
  intro V hV
  have hR : 0 < (2:ℕ)^bits := by positivity
  obtain ⟨a,m,ham,b,hb,span⟩ := x.section_basis n F _ hR hF
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by
    subst m
    apply hV
    exact span.trans (by simp)
  refine ⟨m,hm,b,?_⟩
  have hlog := (x.section_side_log n _ a m hR hm).trans
    (add_le_add (side_cost _ a m bits ham hm x.B x.hB) le_rfl)
  have ht : 0 < (max (2^bits) ⌈x.B * coeffHeight (x.f n)⌉₊ : ℕ) :=
    hR.trans_le (le_max_left _ _)
  have hf := Nat.factorial_pos a
  have hside := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at hside
  intro i
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro w
  rw [Int.norm_eq_abs]
  apply le_trans _ hside
  exact_mod_cast hb i w

end Q484.Quant.QuantitativeInput

