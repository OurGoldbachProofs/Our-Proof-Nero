import Q484.Spectral.Supremum

namespace Q484.Criterion
open Q484.Spectral Real

/-- ModelData.sumBound on an actual array of sites. The spectral
functional can vanish. The value of log at zero is covered by the
nonnegative cost budget. -/
theorem modelSumBound {S L : Type*} [Fintype S] [Fintype L] [Nonempty L]
    {d : S → Type*} [∀ i, Fintype (d i)]
    (φ : ((∀ i, d i) → ℂ) → ℝ)
    (ψ : ((∀ i, L × d i) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix (d i) (L × d i) ℂ) V,
      φ (contractSites A V) ≤ ψ V)
    (add : ∀ U, ψ (blockTensor U) = ∑ j, φ (U j))
    (nonneg : ∀ x, 0 ≤ φ x)
    (scalar : ∀ (c : ℂ) x, φ (c • x) ≤ φ x)
    (D base overhead : ℝ) (hD : 0 < D)
    (hb : 0 ≤ base + overhead)
    (ho : D * (log (Fintype.card L) / log 2) ≤ overhead)
    (c : L → ℂ) (T : L → (∀ i, d i) → ℂ)
    (hT : ∀ l, D * (log (φ (T l)) / log 2) ≤ base) :
    D * (log (φ (∑ l, c l • T l)) / log 2) ≤ base + overhead := by
  rcases (nonneg (∑ l, c l • T l)).eq_or_lt with hz | hp
  · simpa [← hz] using hb
  refine (log_sum_cost D base _ (fun l => φ (c l • T l)) hD hp
    (spectral_sum_le (fun l => c l • T l) φ ψ mono add) ?_).trans
      (add_le_add le_rfl ho)
  intro l
  refine (scalar _ _).trans ?_
  rcases (nonneg (T l)).eq_or_lt with hz | hpos
  · rw [← hz]
    exact (exp_pos _).le
  rw [← Real.log_le_iff_le_exp hpos, le_div_iff₀ hD, mul_comm]
  have h := hT l
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h
  exact h

end Q484.Criterion
