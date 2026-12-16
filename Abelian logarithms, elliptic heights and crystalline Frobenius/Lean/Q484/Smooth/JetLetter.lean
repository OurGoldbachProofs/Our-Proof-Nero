import Q484.Smooth.JetFourierPhase
import Q484.Smooth.JetDescent
import Q484.Smooth.JetCoefficients

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

noncomputable def jetLetter {σ G C R α K : Type*} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → K) (w : α → R → List (Fin d))
    (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K) :=
  finiteJetK (R → JetIndex d J) (fun a => jetFourierPhase χ (μ a)) *
    jetSeriesK (L + full.card * (m-1))
      (∑ i, (retainedPhaseK full m L (v i) ⊗ₖ (1 : Matrix G G K)) ⊗ₖ tensorJetWord K J (w i))

end Q484.Smooth
