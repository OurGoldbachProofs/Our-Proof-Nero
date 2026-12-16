import Q484.Smooth.MultiJointRank
import Q484.Smooth.MultiJetSymbol
import Q484.Smooth.JetLetterNorm
import Q484.Smooth.JetCharacterCard
import Q484.Smooth.JetLetterDen
import Q484.Smooth.SimplexSample
import Q484.Smooth.MultiCharacter

open scoped NumberField

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 5500000 in
theorem simplexFree {σ G R α K : Type*} [Field K] [NumberField K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype R] [DecidableEq R] [Fintype α]
    {d N : ℕ} [NeZero N] (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (pattern : α → R → Option (Fin d))
    (χ : R → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (μ : RetainedBox full m L → (R → G) → K)
    (M D : R → Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (qPhase : (R → JetIndex d J × G) → ℂ × (σ → ℂ))
    (hμ : ∀ a (f : R → JetIndex d J × G), τ (μ a (fun r => (f r).2)) = Complex.exp (qPhase f).1)
    (hq : ∀ f, (qPhase f).2 = ∑ i, (∏ r, ((multiJetWord pattern i r).map
      (simplexNode (M r) (q r (f r).2) (f r).1)).prod) • (fun j => τ (v i j)))
    (hroot : ∀ a t, ∃ n : ℕ, n ≠ 0 ∧ μ a t ^ n = 1)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound) :
    let w := multiJetWord pattern
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let E := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (R → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (jetLetter full m L J v w (multiCharacter χ) μ i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (jetLetter full m L J v w (multiCharacter χ) μ i j)‖ ≤
      (1 + Fintype.card α * (Fintype.card σ : ℝ) * bound * (1 + J : ℝ)^Fintype.card R) ^ T) ∧
    C * E = 1 ∧ E * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card R) ∧
    (∀ i j, ‖E i j‖ ≤ simplexLoss d J B ^ Fintype.card R) ∧
    J * ((jetLetter full m L J v w (multiCharacter χ) μ).map τ -
      C * Matrix.blockDiagonal (fun f => phaseAction full m L (qPhase f)) * E).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × (R → G)) × (R → JetIndex d J)) := by
  let V : R → Matrix G (JetIndex d J × G) ℂ :=
    fun r => Matrix.of fun b f => simplexP τ (χ r) b f.2
  have hs (r : R) := simplexSamplePair τ (χ r) J (M r) (D r) (q r)
    (hχ r) (hDM r) hB (hM r) (hD r) hH hr
  intro w A T C E
  refine ⟨jetLetterDen full m L J v w (multiCharacter χ) μ hroot den hden,
    fun ψ => jetLetterNorm ψ full m L J v w (multiCharacter χ) μ hroot
      (jetCharacter_card (multiCharacter χ) (multiCharacter_injective χ hχ))
      hb (hall ψ) (multiJetWord_length pattern), ?_⟩
  exact multiJointRank (F := JetIndex d J × G) τ hd full m L J v w
    (multiJetWord_length pattern) (multiCharacter χ)
    (multiCharacter_injective χ hχ) μ (fun f r => (f r).2) V
    (multiCharacter_eval τ χ (fun _ (f : JetIndex d J × G) => f.2) V (fun _ _ _ => rfl))
    (fun r f => simplexNode (M r) (q r f.2) f.1) qPhase hμ hq
    (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    (fun r => (hs r).1) (fun r => (hs r).2.1)
    (b := Real.exp (J * H)) (c := simplexLoss d J B)
    (fun r => (hs r).2.2.1) (fun r => (hs r).2.2.2.1) (fun r => (hs r).2.2.2.2)

end Q484.Smooth
