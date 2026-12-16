import Q484.Smooth.JetLetter
import Q484.Smooth.JetFourierDen
import Q484.Smooth.JetOperatorDen

namespace Q484.Smooth
open Q484.Compression
open scoped NumberField

theorem jetLetterDen {σ G C R α K : Type*} [Field K] [NumberField K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → K) (w : α → R → List (Fin d))
    (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1) (c : ℕ)
    (hv : ∀ i j, (c : K) * v i j ∈ (integralClosure ℤ K).toSubring) :
    let T := L + full.card * (m-1)
    ∀ i j, IdealClears (Ideal.span {((Fintype.card G * c ^ T * T.factorial : ℕ) : 𝓞 K)})
      (jetLetter full m L J v w χ μ i j) := by
  intro T
  exact jetFourierDen χ μ hμ _ c T (jetOperatorDen G full m L J v w (c : K) hv)

end Q484.Smooth
