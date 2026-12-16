import Q484.Smooth.JetLetter
import Q484.Smooth.JetFourierNorm
import Q484.Smooth.JetOperatorNorm
import Q484.Smooth.JetSeriesNorm

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 1500000 in
theorem jetLetterNorm {σ G C R α K : Type*} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ) (v : α → σ → K)
    (w : α → R → List (Fin d)) (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K)
    (hμ : ∀ a c, ∃ n : ℕ, n ≠ 0 ∧ μ a c ^ n = 1) (hc : Fintype.card C ≤ Fintype.card G)
    {b : ℝ} (hb : 0 ≤ b) (hv : ∀ i j, ‖τ (v i j)‖ ≤ b)
    (hw : ∀ i r, (w i r).length ≤ 1) :
    ∀ i j, ‖τ (jetLetter full m L J v w χ μ i j)‖ ≤
      (1 + Fintype.card α * (Fintype.card σ : ℝ) * b * (1 + J : ℝ)^Fintype.card R) ^
        (L + full.card * (m-1)) := by
  unfold jetLetter
  intro i j
  refine jetSeriesK_norm τ _ _ _ ?_ (jet_operator_norm τ full m L v w hb hv hw)
    (finiteJetK_norm τ χ μ hμ hc) i j
  positivity

end Q484.Smooth
