import Q484.Scales.Paper

namespace Q484.ExtensionsFull
open Filter Q484.Scales

theorem shapeCore {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    ∀ᶠ i in atTop,
    let P := precision a (m i) (D i)
    let R := smoothR (m i)
    let Q := (2:ℝ)^(P*R^(E+1))
    ∀ A s a' H : ℕ, A ≤ auxU k (m i) → 1 ≤ A → s ≤ A → 0 < a' → 0 < H →
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H →
      (H:ℝ) ≤ Q ∧ (A:ℝ)+1 ≤ Q := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 zero_lt_one).def zero_lt_one] with i hm hd hr hu
  intro P R Q A s a' H haux hA hs ha' hH hshape
  have hR : 1 ≤ R := hr
  have hP : 1 ≤ P := by
    unfold P precision
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hAR : (A:ℝ) ≤ R := by
    simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (smoothR_pos _),
      one_mul] at hu
    exact (Nat.cast_le.mpr haux).trans hu
  have hcost : (A:ℝ) ≤ P*R^(E+1) := by
    refine hAR.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) hP))
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hR (show (1:ℝ) ≤ E+1 by linarith)
  have hq : (2:ℝ)^(A:ℝ) ≤ Q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost
  constructor
  · refine le_trans ?_ hq
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (Nat.cast_pos.mpr hH)).mp
    have hla : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num)
      (show (1:ℝ) ≤ A by exact_mod_cast hA)
    have hlb : 0 ≤ Real.logb 2 a' := Real.logb_nonneg (by norm_num)
      (show (1:ℝ) ≤ a' by exact_mod_cast (show 1 ≤ a' by omega))
    have hs' : (s:ℝ) ≤ A := Nat.cast_le.mpr hs
    have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
    linarith only [hla,hlb,hshape,hs',hA']
  · refine le_trans ?_ hq
    rw [Real.rpow_natCast]
    exact_mod_cast (show A+1 ≤ 2^A from Nat.lt_two_pow_self)

#print axioms shapeCore
end Q484.ExtensionsFull
