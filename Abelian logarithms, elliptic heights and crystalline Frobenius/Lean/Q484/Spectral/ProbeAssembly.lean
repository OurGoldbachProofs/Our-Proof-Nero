import Q484.Spectral.SweepAssembly

namespace Q484.Spectral

theorem planarOfProbe (w M A L a b : ℝ) (hl : 0 ≤ L) (hn : 0 ≤ a+b) (hr : a+b ≤ 2/3)
    (sweep : ∀ η : ℝ, 0 < η → ∃ W : ℝ, ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C : ℝ, ∀ δ : ℝ, 0 < δ →
        Nonempty (SweepEstimates (w+3*W) (M+3*W+η) (A-M) (L+η) l u C δ)) :
    (1-(a+b))*(w-M) ≤ (a+b)*(A-w) + L*patternEntropy (a+b) := by
  have bound (η : ℝ) (hη : 0 < η) :
      w ≤ M + (a+b)*(A-M) + L*patternEntropy (a+b) +
        η*(1+patternEntropy (a+b)) := by
    obtain ⟨W, hW⟩ := sweep η hη
    linarith only [planarOfSweep (w+3*W) (M+3*W+η) (A-M) (L+η) a b
      (add_nonneg hl hη.le) hn hr hW]
  by_contra! h
  by_cases hp : 0 < 1+patternEntropy (a+b)
  · let gap := w - (M + (a+b)*(A-M) + L*patternEntropy (a+b))
    have hg : 0 < gap := by unfold gap; linarith only [h]
    have hb := bound (gap / 2 / (1+patternEntropy (a+b))) (by positivity)
    rw [div_mul_cancel₀ _ hp.ne'] at hb
    unfold gap at hb hg
    linarith only [hb, hg]
  · linarith only [bound 1 one_pos, h, le_of_not_gt hp]

end Q484.Spectral
