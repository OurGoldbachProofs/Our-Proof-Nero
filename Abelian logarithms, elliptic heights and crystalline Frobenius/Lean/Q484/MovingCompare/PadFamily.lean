import Q484.MovingCompare.PadCard
import Q484.MovingCompare.PadScale
import Q484.MovingCompare.BasisTile
import Q484.MovingCompare.PadWord

namespace Q484.MovingCompare
open Q484.Stopping Q484.Compression Q484.Scales Filter Real
set_option maxHeartbeats 2000000

theorem eventual_pad_card {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
    ∀ {W : Submodule ℚ ((Fin k → Fin d) → ℚ)} {w : ℕ},
      Module.Basis (Fin w) ℤ (lattice W) →
    ∀ {C Q idx f H : ℕ}, 0 < idx → 0 < f → f ≤ auxU k (m i) →
      C * (idx * (m i ^ k)^w) = (m i ^ k)^(d^k) →
      (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log (D i))) →
    let dim := H*(m i ^ k)^(d^k*f)
    let pad := (C*(m i ^ k)^w*Q)^f * tileRows idx Q ^ f * H - dim
    ∀ {Ξ : Type} (word : List Ξ) (cost : Ξ → ℕ) {B B' : ℝ}, 0 ≤ B →
      (∀ a ∈ word, (cost a:ℝ) * smoothR (m i)^31 ≤ dim * B) →
      (word.length:ℝ) ≤ B' * smoothR (m i) →
      (((if word.isEmpty then pad else 0) + (word.map cost).sum : ℕ) : ℝ) *
        smoothR (m i)^30 ≤ dim * (1+B*B') := by
  filter_upwards [eventual_pad_size h hk (d^k) hη,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hs hr
  intro W w v C Q idx f H hi hf hfu hfreq hbudget dim pad Ξ word cost B B' hb hc hl
  have ht := pad_budget hi hf (smoothR_pos _) hbudget (hs w f (lattice_width v) hf hfu)
  exact pad_word word cost (smoothR_pos _) hb hc hl (pad_card (H := H) hr hi hfreq ht)

end Q484.MovingCompare
