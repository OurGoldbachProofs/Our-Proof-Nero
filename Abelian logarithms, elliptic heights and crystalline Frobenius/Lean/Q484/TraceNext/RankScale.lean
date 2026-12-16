import Q484.TraceNext.Rank
import Q484.Scales.Paper

namespace Q484.TraceNext
open Q484.Scales Filter

/-- For each fixed exponent the eventual threshold is independent of the
station, embedding, word list, and sizes of both matrix spaces. -/
theorem station_rank_negligible {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) (c ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let U := (auxU k (m j) : ℝ)
      ∀ {L : Type} (terms : List (ℂ × List L)) (cost : L → ℕ)
          (dim extra corr rank : ℕ),
      (terms.length : ℝ) ≤ 3 * R →
      (∀ t ∈ terms, (t.2.length : ℝ) ≤ R) →
      (extra : ℝ) * R^3 ≤ dim →
      (∀ l, (cost l : ℝ) * R^3 ≤ dim) →
      (corr : ℝ) * U^c ≤ ε / 2 * dim →
      rank ≤ corr + ((terms.map fun t => if t.2.isEmpty then extra else 0).sum +
        (terms.map fun t => (t.2.map cost).sum).sum) →
      (rank : ℝ) * U^c ≤ ε * dim := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k c one_pos).bound (show 0 < ε / 12 by positivity)] with j hr hs
  intro R U L terms cost dim extra corr rank ht hl hx hb hc hcharge
  have hu : 0 ≤ U := Nat.cast_nonneg _
  have hs' : U^c ≤ ε / 12 * R := by
    change ‖U^c‖ ≤ ε / 12 * ‖R^(1 : ℝ)‖ at hs
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu c),
      abs_of_pos (show 0 < R from smoothR_pos _)] using hs
  have hw : 12 * (U^c / ε) ≤ R := by
    rw [← mul_div_assoc, div_le_iff₀ he]
    linarith only [hs']
  have hc' : 2 * (corr : ℝ) * (U^c / ε) ≤ dim := by
    rw [← mul_div_assoc, div_le_iff₀ he]
    linarith only [hc]
  have result := station_rank_bound terms cost dim extra corr rank R (U^c / ε)
    hr (by positivity) hw ht hl hx hb hc' hcharge
  rw [← mul_div_assoc, div_le_iff₀ he, mul_comm (dim : ℝ)] at result
  exact result

end Q484.TraceNext
