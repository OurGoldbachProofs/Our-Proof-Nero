import Q484.Upper.RightAlphabet
import Q484.Smooth.JetLetterRank
import Q484.Smooth.OrbitJetPhase

namespace Q484.Upper
open Q484.Smooth
open Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 3500000 in
theorem rightJetError {σ G F R α K B : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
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
      ∀ {X : Type*} [Fintype X] [DecidableEq X] (e : X → (A × G) × (R → JetIndex d J))
        (Z : Matrix X X K) {δ : ℝ} {r : ℕ},
        0 < J →
        Fintype.card R * d * T * Fintype.card ((A × G) × (R → JetIndex d J)) ≤ J * r →
        (∀ i j, ‖τ (Z i j) - τ (jetLetter full m L J v w χ μ (e i) (e j))‖ ≤ δ) →
        ∃ L₀ E : Matrix X X ℂ,
          Z.map τ = (C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * D).submatrix e e
            + L₀ + E ∧ L₀.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro A T C D hcd hC X _ _ e Z δ r hj hs he
  let P := (jetLetter full m L J v w χ μ).map τ
  let Q := C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * D
  have hr : (P - Q).rank ≤ r := Nat.le_of_mul_le_mul_left
    ((jetLetterRank τ hd full m L J v w hw χ hχ μ p U hU z q hμ hq C D hcd hC).trans hs) hj
  refine ⟨(P - Q).submatrix e e, Z.map τ - P.submatrix e e, ?_,
    (Matrix.rank_submatrix_le _ _ _).trans hr, he⟩
  change Z.map τ = Q.submatrix e e + (P.submatrix e e - Q.submatrix e e) +
    (Z.map τ - P.submatrix e e)
  abel

end Q484.Upper
