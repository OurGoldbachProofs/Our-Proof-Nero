import Q484.MovingCompare.PadFamily
import Q484.MovingCompare.WordCap
import Q484.MovingCompare.PadScale
import Q484.MovingCompare.BasisTile
import Q484.MovingCompare.PadWord

namespace Q484.MovingCompare
open Q484.Stopping Q484.Compression Q484.Scales Filter Real
set_option maxHeartbeats 2000000

theorem eventual_pad_cap {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
    ∀ {W : Submodule ℚ ((Fin k → Fin d) → ℚ)} {w : ℕ},
      Module.Basis (Fin w) ℤ (lattice W) →
    ∀ {C Q idx f H : ℕ}, 0 < idx → 0 < f → f ≤ auxU k (m i) →
      C * (idx * (m i ^ k)^w) = (m i ^ k)^(d^k) →
      (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log (D i))) →
    let dim := H*(m i ^ k)^(d^k*f)
    let pad := (C*(m i ^ k)^w*Q)^f * tileRows idx Q ^ f * H - dim
    ∀ B B' : ℝ, 0 ≤ B → 0 ≤ B' →
    ∃ q : ℕ, (q:ℝ) * smoothR (m i)^30 ≤ dim * (1+B*B') ∧
    ∀ {Ξ : Type} (word : List Ξ) (cost : Ξ → ℕ),
      (∀ a ∈ word, (cost a:ℝ) * smoothR (m i)^31 ≤ dim * B) →
      (word.length:ℝ) ≤ B' * smoothR (m i) →
      ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ q := by
  filter_upwards [eventual_pad_card h hk d hη] with i hp
  intro W w v C Q idx f H hi hf hfu hfreq hbudget dim pad B B' hb hb'
  obtain ⟨hq,hall⟩ := word_cap (X := dim) (B := 1+B*B') (smoothR_pos (m i)) (by positivity)
  refine ⟨_,hq,?_⟩
  intro Ξ word cost hc hl
  exact hall _ (hp (H := H) v hi hf hfu hfreq hbudget word cost hb hc hl)

end Q484.MovingCompare
