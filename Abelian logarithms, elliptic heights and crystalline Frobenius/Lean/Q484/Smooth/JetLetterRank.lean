import Q484.Smooth.JetLetter
import Q484.Smooth.OrbitJetPhase

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 3500000 in
theorem jetLetterRank {σ G F R α K B : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype α] [Fintype B]
    {d : ℕ} (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (w : α → R → List (Fin d)) (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : B → G →* Kˣ) (hχ : Function.Injective χ) (μ : RetainedBox full m L → B → K)
    (p : F → B) (U : Matrix G F ℂ) (hU : ∀ b f, U b f = τ (χ (p f) b : K))
    (z : F → R → Fin d → ℂ) (q : F → ℂ × (σ → ℂ))
    (hμ : ∀ a f, τ (μ a (p f)) = Complex.exp (q f).1)
    (hq : ∀ f, (q f).2 = ∑ i, (∏ r, ((w i r).map (z f r)).prod) • (fun j => τ (v i j))) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    ∀ (C : Matrix ((A × G) × (R → JetIndex d J)) (A × F) ℂ)
      (D : Matrix (A × F) ((A × G) × (R → JetIndex d J)) ℂ),
      C * D = 1 →
      (∀ y a x, C (y,a) x = ((1 : Matrix A A ℂ) ⊗ₖ U) y x * tensorJetColumn J (z x.2) a) →
      J * ((jetLetter full m L J v w χ μ).map τ -
        C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * D).rank ≤
        Fintype.card R * d * T * Fintype.card ((A × G) × (R → JetIndex d J)) := by
  intro A T C D hcd hC
  refine orbitJetPhase τ full m L hd v w hw U z q hq
    (fun a => jetFourierPhase χ (μ a)) C D hcd hC ?_
  intro a b f
  rw [← hμ a f]
  exact jetFourierPhase_map τ χ hχ (μ a) U p hU b f

end Q484.Smooth
