import Q484.Scales.PhysicalLimit

namespace Q484.Scales.PaperScale
open Filter

theorem physical_height {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W₁ := (m i:ℝ) * smoothR (m i)^(C+1)
      ∀ W : ℝ, 0 ≤ W → W ≤ (m i:ℝ) * smoothR (m i)^C →
        ((U+3+U^2+2*(U^2+⌈W⌉₊)*U : ℕ) : ℝ) ≤ W₁ ∧ W ≤ W₁ := by
  filter_upwards [h.physical_limit hk, (h.U_R k 2 zero_lt_one).def zero_lt_one,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hi hr hR
  intro U W₁ W hw hW
  have hR' : 1 ≤ smoothR (m i) := hR
  have hr' : (U:ℝ)^2 ≤ smoothR (m i) := by
    rw [one_mul, Real.rpow_one, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (smoothR_pos _)] at hr
    exact hr
  have hu : 1024 ≤ U := hi.1
  have hu' : (1024:ℝ) ≤ U := by exact_mod_cast hu
  have hm : U^2 ≤ m i := (Nat.pow_le_pow_right (by omega : 0 < U)
    (by decide : 2 ≤ 500)).trans hi.2.1
  let M := (m i:ℝ) * smoothR (m i)^C
  have hsq : (U:ℝ)^2 ≤ M := (show (U:ℝ)^2 ≤ (m i:ℝ) by exact_mod_cast hm).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR' hC))
  have hm' : 1 ≤ M := by nlinarith
  have hw' : (⌈W⌉₊:ℝ) ≤ 2*M := by
    have hwm : W ≤ M := hW
    linarith [Nat.ceil_lt_add_one hw]
  have heq : W₁ = M * smoothR (m i) := by
    unfold W₁ M
    rw [Real.rpow_add (smoothR_pos _), Real.rpow_one, mul_assoc]
  rw [heq]
  refine ⟨?_, hW.trans (le_mul_of_one_le_right (by linarith : 0 ≤ M) hR')⟩
  push_cast
  calc
    _ ≤ 5*M + 6*M*(U:ℝ) := by
      have hsum : (U:ℝ)^2 + (⌈W⌉₊:ℝ) ≤ 3*M := by linarith
      have huM : (U:ℝ) ≤ M := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
    _ = M * (5 + 6*(U:ℝ)) := by ring
    _ ≤ M * smoothR (m i) :=
      mul_le_mul_of_nonneg_left (le_trans (by nlinarith : 5 + 6*(U:ℝ) ≤ (U:ℝ)^2) hr')
        (by linarith)

end Q484.Scales.PaperScale
