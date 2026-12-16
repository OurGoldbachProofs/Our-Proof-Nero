import Q484.Main.Orbit

/-! An explicit tolerance for both numerical conditions in Main.GridLevel.
The translation and sample families include the anchor at none. -/
namespace Q484.Readout
open Q484.Main
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k count : ℕ}
    (Φ : PowerSpace ι k →L[ℂ] ℂ)
    (T : Option (Fin count) → PowerSpace ι k →L[ℂ] PowerSpace ι k)
    (Z : Option (Fin count) → PowerSpace ι k)
    (d f : Option (Fin count) → ℂ)

def gridErrorSlope (i : Option (Fin count)) : ℝ :=
  (1 + ‖Φ‖ / (‖Φ (Z none)‖ / 2) * (‖Z none‖ + ‖T none‖)) *
    (‖d i‖ * (‖T i‖ + ‖f i / f none‖ * ‖T none‖))

def gridTolerance (radius : ℝ) : ℝ :=
  min 1 (min (‖Φ (Z none)‖ / 2) radius /
    (1 + ‖Φ‖ * ‖T none‖ + ∑ i, gridErrorSlope Φ T Z d f i))

theorem grid_precision (h : PowerSpace ι k) {radius : ℝ}
    (ha : Φ (Z none) ≠ 0) (hr : 0 < radius) :
    0 < gridTolerance Φ T Z d f radius ∧
    ∀ v : PowerSpace ι k, ‖h - v‖ < gridTolerance Φ T Z d f radius →
      ‖Φ‖ * (‖T none‖ * ‖h - v‖) < ‖Φ (Z none)‖ / 2 ∧
      ∀ i, (1 + ‖Φ‖ / (‖Φ (Z none)‖ / 2) *
        (‖Z none‖ + ‖T none‖ * ‖h - v‖)) *
        (‖d i‖ * (‖T i‖ * ‖h - v‖ +
          ‖f i / f none‖ * (‖T none‖ * ‖h - v‖))) ≤ radius := by
  have hs (i) : 0 ≤ gridErrorSlope Φ T Z d f i := by
    unfold gridErrorSlope
    positivity
  have hsum : 0 ≤ ∑ i, gridErrorSlope Φ T Z d f i :=
    Finset.sum_nonneg fun i _ => hs i
  have hden : 0 < 1 + ‖Φ‖ * ‖T none‖ + ∑ i, gridErrorSlope Φ T Z d f i := by
    positivity
  have hhalf : 0 < ‖Φ (Z none)‖ / 2 := half_pos (norm_pos_iff.mpr ha)
  unfold gridTolerance
  refine ⟨lt_min zero_lt_one (div_pos (lt_min hhalf hr) hden), ?_⟩
  intro v hv
  obtain ⟨hone, hsmall⟩ := lt_min_iff.mp hv
  have hbound := (lt_div_iff₀ hden).mp hsmall
  rw [mul_comm] at hbound
  obtain ⟨hanchor, hprec⟩ := lt_min_iff.mp hbound
  constructor
  · rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hsum))
      (norm_nonneg _)) hanchor
  intro i
  have hi : gridErrorSlope Φ T Z d f i ≤ ∑ j, gridErrorSlope Φ T Z d f j :=
    Finset.single_le_sum (f := gridErrorSlope Φ T Z d f) (fun j _ => hs j)
      (Finset.mem_univ i)
  apply le_trans _ hprec.le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (hi.trans (le_add_of_nonneg_left (show 0 ≤ 1 + ‖Φ‖ * ‖T none‖ by positivity)))
    (norm_nonneg (h - v)))
  unfold gridErrorSlope
  rw [mul_assoc _ (‖d i‖ * _) ‖h - v‖, mul_assoc ‖d i‖, add_mul ‖T i‖,
    mul_assoc ‖f i / f none‖]
  have ht : ‖T none‖ * ‖h - v‖ ≤ ‖T none‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hone.le
  gcongr

end
end Q484.Readout
