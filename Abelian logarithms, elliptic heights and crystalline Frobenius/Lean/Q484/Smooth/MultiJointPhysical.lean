import Q484.Smooth.MultiJointRank
import Q484.Smooth.MultiJetSymbol
import Q484.Smooth.JetLetterNorm
import Q484.Smooth.JetCharacterCard
import Q484.Smooth.JetLetterDen
open scoped NumberField

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 4500000 in
theorem multiJointPhysical {σ G F R α K B : Type*} [Field K] [NumberField K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype α] [Fintype B]
    {d : ℕ} (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (pattern : α → R → Option (Fin d))
    (χ : B → (R → G) →* Kˣ) (hχ : Function.Injective χ) (μ : RetainedBox full m L → B → K)
    (p : (R → F) → B) (V : R → Matrix G F ℂ)
    (hV : ∀ b f, jointMatrix V b f = τ (χ (p f) b : K))
    (z : R → F → Fin d → ℂ) (q₀ : α → ℂ × (σ → ℂ)) (scale : ℂ)
    (hμ : ∀ a f, τ (μ a (p f)) = Complex.exp (scale • (∑ i, (∏ r, ((pattern i r).map (z r (f r))).getD 1) • q₀ i)).1)
    (hv : ∀ i j, τ (v i j) = scale * (q₀ i).2 j)
    (hroot : ∀ a t, ∃ n : ℕ, n ≠ 0 ∧ μ a t ^ n = 1)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (U : R → Matrix (JetIndex d J × G) F ℂ) (D : R → Matrix F (JetIndex d J × G) ℂ)
    (hdu : ∀ r, D r * U r = 1) (hud : ∀ r, U r * D r = 1)
    {b c : ℝ} (hu : ∀ r y i, ‖U r y i‖ ≤ b) (hd' : ∀ r i y, ‖D r i y‖ ≤ c)
    (hcol : ∀ r a y f, U r (a,y) f = V r y f * multiJetColumn J (z r f) a) :
    let w := multiJetWord pattern
    let q := fun f : R → F => scale • (∑ i, (∏ r, ((pattern i r).map (z r (f r))).getD 1) • q₀ i)
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A U
    let E := multiJointD A D
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (R → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (jetLetter full m L J v w χ μ i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (jetLetter full m L J v w χ μ i j)‖ ≤
      (1 + Fintype.card α * (Fintype.card σ : ℝ) * bound * (1 + J : ℝ)^Fintype.card R) ^ T) ∧
    C * E = 1 ∧ E * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ b ^ Fintype.card R) ∧ (∀ i j, ‖E i j‖ ≤ c ^ Fintype.card R) ∧
    J * ((jetLetter full m L J v w χ μ).map τ -
      C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * E).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × (R → G)) × (R → JetIndex d J)) := by
  intro w q A T C E
  refine ⟨jetLetterDen full m L J v w χ μ hroot den hden,
    fun ψ => jetLetterNorm ψ full m L J v w χ μ hroot (jetCharacter_card χ hχ) hb (hall ψ) (multiJetWord_length pattern), ?_⟩
  exact multiJointRank τ hd full m L J v w (multiJetWord_length pattern) χ hχ μ p V hV z q hμ
    (fun f => multiJetSymbol pattern τ q₀ scale v hv (fun r => z r (f r))) U D hdu hud hu hd' hcol

end Q484.Smooth


