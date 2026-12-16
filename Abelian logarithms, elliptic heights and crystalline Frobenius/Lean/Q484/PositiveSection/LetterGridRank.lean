import Q484.MovingCompare.CorrectedRank
import Q484.MovingCompare.GridExceptionRank
import Q484.Readout.GridComplete
import Q484.Smooth.JetLayers

namespace Q484.PositiveSection
open Filter Q484.Readout Q484.Scales Q484.Smooth Q484.MovingCompare
open scoped Classical

theorem letterGridRank {m aux : ℕ → ℕ} (scale : PaperScale m aux) (cc : ℕ) :
    ∀ᶠ j in atTop, let R := smoothR (m j)
    ∀ {N n d J : ℕ} [NeZero N] {Y K : Type} [Field K] [Fintype Y] [DecidableEq Y]
      (idx : Y ≃ FullGrid (Fin n) N × ↥(jetIndices d J)) (bad : Finset (FullGrid (Fin n) N))
      (U : Matrix Y Y K),
      0 < Fintype.card Y → bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) →
      ((1-U).rank:ℝ) * R^31 ≤ Fintype.card Y * (2 * (cc:ℝ)) →
      ((bad.card * (jetIndices d J).card : ℕ):ℝ) * R^31 ≤ Fintype.card Y * (2:ℝ) ∧
      ((bad.card * (jetIndices d J).card + (1-U).rank : ℕ):ℝ) / Fintype.card Y ≤ (R^18)⁻¹ := by
  filter_upwards [eventual_corrected_rank scale 2 (2*(cc:ℝ)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 32)] with j hc hr
  intro R N n d J _ Y K _ _ _ idx bad U hY hb hU
  have h := grid_exception_rank idx R hr bad hb
  rw [Fintype.card_coe] at h
  exact ⟨h,hc _ _ _ hY h hU⟩

end Q484.PositiveSection
