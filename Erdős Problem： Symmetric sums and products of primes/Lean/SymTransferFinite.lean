import SymBase
open MeasureTheory Filter SymPrime
open scoped Classical ENNReal
namespace SymTransfer
noncomputable section

theorem bad_finite {R : Set ℕ} {σ B : ℝ} {ω : Ω} (h : bad R σ B ω) :
    (∑' n : ℕ, if n ∈ R ∧ 0 < n ∧ 0 < σ * (ω n + ω (-↑n)) then (n : ℝ≥0∞)⁻¹ else 0) < ∞ := by
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal B < ∞ from ENNReal.ofReal_lt_top)
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  apply le_trans _ (ENNReal.ofReal_le_ofReal (h N))
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  let S := (Finset.Icc 1 N).filter (fun i => i ∈ R ∧ 0 < σ * (ω (i:ℤ) + ω (-(i:ℤ))))
  rw [← Finset.sum_filter]
  apply le_trans (b := ∑ i ∈ (Finset.range N).filter (fun n => n ∈ R ∧ 0 < n ∧ 0 < σ * (ω n + ω (-↑n))), ENNReal.ofReal ((i:ℝ)⁻¹)) _
  · apply Finset.sum_le_sum_of_subset
    intro i hi
    obtain ⟨hi,hr,ip,hg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ip,(Finset.mem_range.mp hi).le⟩,hr,hg⟩
  · apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_inv_of_pos (show (0:ℝ) < i by exact_mod_cast (Finset.mem_filter.mp hi).2.2.1)]
    simp
#print axioms bad_finite
end
end SymTransfer
