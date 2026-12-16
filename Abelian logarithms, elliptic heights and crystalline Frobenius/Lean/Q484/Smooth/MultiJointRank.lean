import Q484.Smooth.JetLetterRank
import Q484.Smooth.MultiJointLift

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 4500000 in
theorem multiJointRank {σ G F R α K B : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype α] [Fintype B]
    {d : ℕ} (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (w : α → R → List (Fin d)) (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : B → (R → G) →* Kˣ) (hχ : Function.Injective χ) (μ : RetainedBox full m L → B → K)
    (p : (R → F) → B) (V : R → Matrix G F ℂ)
    (hV : ∀ b f, jointMatrix V b f = τ (χ (p f) b : K))
    (z : R → F → Fin d → ℂ) (q : (R → F) → ℂ × (σ → ℂ))
    (hμ : ∀ a f, τ (μ a (p f)) = Complex.exp (q f).1)
    (hq : ∀ f, (q f).2 = ∑ i, (∏ r, ((w i r).map (z r (f r))).prod) • (fun j => τ (v i j)))
    (U : R → Matrix (JetIndex d J × G) F ℂ) (D : R → Matrix F (JetIndex d J × G) ℂ)
    (hdu : ∀ r, D r * U r = 1) (hud : ∀ r, U r * D r = 1)
    {b c : ℝ} (hu : ∀ r y i, ‖U r y i‖ ≤ b) (hd' : ∀ r i y, ‖D r i y‖ ≤ c)
    (hcol : ∀ r a y f, U r (a,y) f = V r y f * multiJetColumn J (z r f) a) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A U
    let E := multiJointD A D
    C * E = 1 ∧ E * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ b ^ Fintype.card R) ∧ (∀ i j, ‖E i j‖ ≤ c ^ Fintype.card R) ∧
    J * ((jetLetter full m L J v w χ μ).map τ -
      C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * E).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × (R → G)) × (R → JetIndex d J)) := by
  intro A T C E
  obtain ⟨hce,hec,hc,he⟩ := multiJointLift A U D hdu hud hu hd'
  exact ⟨hce,hec,hc,he,jetLetterRank τ hd full m L J v w hw χ hχ μ p (jointMatrix V) hV
    (fun f r => z r (f r)) q hμ hq C E hce (multiJointColumn A U V z hcol)⟩

end Q484.Smooth
