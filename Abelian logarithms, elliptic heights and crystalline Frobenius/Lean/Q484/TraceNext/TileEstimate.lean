import Q484.TraceNext.TileBoundary
import Q484.TraceNext.TileCubes

namespace Q484.TraceNext
open Q484.Compression

/-- The boundary estimate already controls the omitted volume. Thus
the polynomial width of the padded boxes follows from d ≤ m alone. -/
theorem tileEstimate {w d N m : ℕ} (q : Fin w → ℕ) (δ : Fin w → ℤ)
    (hd : 0 < d) (hm : d ≤ m) (hq : ∀ j, 0 < q j)
    {W : ℝ} (hw : 1 ≤ W)
    (hc : W * (((∏ j, q j : ℕ):ℝ) / d +
      ∑ j, ((δ j).natAbs:ℝ) / (N * q j : ℕ)) ≤ 1)
    (a : Fin w) :
    (∏ i, q i) ≤ d ∧ tileRows d (∏ i, q i) ≤ m ∧
    ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ 2*m*N := by
  have hv : ((∏ j, q j : ℕ):ℝ) / d ≤ 1 :=
    (le_add_of_nonneg_right (by positivity :
      0 ≤ ∑ j, ((δ j).natAbs:ℝ) / (N * q j : ℕ))).trans
      ((le_mul_of_one_le_left (by positivity) hw).trans hc)
  have hQ : (∏ i, q i) ≤ d := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd : (0:ℝ)<d), one_mul] at hv
    exact_mod_cast hv
  exact ⟨hQ, tileExtent N q a hq hd hQ hm⟩

end Q484.TraceNext
