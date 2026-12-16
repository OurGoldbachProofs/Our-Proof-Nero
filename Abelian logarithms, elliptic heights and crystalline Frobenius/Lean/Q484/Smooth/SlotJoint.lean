import Q484.Smooth.SimplexJoint
import Q484.Smooth.SlotCoefficients
import Q484.Smooth.SimplexSample
import Q484.Smooth.MultiCharacter

open scoped NumberField

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 5500000 in
theorem slotJoint {σ G R K : Type} [Field K] [NumberField K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype R] [DecidableEq R]
    {k d N : ℕ} [NeZero N] (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : (Fin k → Fin d) → σ → K) (slot : Fin k ↪ R)
    (χ : R → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1) (u : ℂ) (hu : τ ζ = Complex.exp u) (weight : (Fin k → Fin d) → ℤ)
    (M D : R → Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound) :
    let pattern := slotPattern slot (fun _ => @id (Fin d))
    let w := multiJetWord pattern
    let μ := fun (_ : RetainedBox full m L) (g : R → G) => ζ ^ (slotResidue slot q weight g).val
    let phase := fun f : R → JetIndex d J × G =>
      ∑ a : Fin k → Fin d, (∏ t, (slotLift slot q f t (a t) : ℂ)) •
        slotTransform (fun t => M (slot t)) (slotCoefficients slot D τ u weight v) 1 a
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let E := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    (∀ i j, IdealClears (Ideal.span {((Fintype.card (R → G) * den ^ T * T.factorial : ℕ) : 𝓞 K)})
      (jetLetter full m L J v w (multiCharacter χ) μ i j)) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (jetLetter full m L J v w (multiCharacter χ) μ i j)‖ ≤
      (1 + Fintype.card (Fin k → Fin d) * (Fintype.card σ : ℝ) * bound * (1 + J : ℝ)^Fintype.card R) ^ T) ∧
    C * E = 1 ∧ E * C = 1 ∧
    (∀ i j, ‖C i j‖ ≤ Real.exp (J * H) ^ Fintype.card R) ∧
    (∀ i j, ‖E i j‖ ≤ simplexLoss d J B ^ Fintype.card R) ∧
    J * ((jetLetter full m L J v w (multiCharacter χ) μ).map τ -
      C * Matrix.blockDiagonal (fun f => phaseAction full m L (phase f)) * E).rank ≤
      Fintype.card R * d * T * Fintype.card ((A × (R → G)) × (R → JetIndex d J)) := by
  intro pattern w μ phase A T C E
  have hroot (a : RetainedBox full m L) (g : R → G) : ∃ n : ℕ, n ≠ 0 ∧ μ a g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    rw [show μ a g = ζ ^ (slotResidue slot q weight g).val from rfl, ← pow_mul, mul_comm,
      pow_mul, hζ, one_pow]
  have hphase : phase = fun f : R → JetIndex d J × G => (1 : ℂ) •
      (∑ b : Fin k → Fin d, (∏ r, ((pattern b r).map
        (simplexNode (M r) (q r (f r).2) (f r).1)).getD 1) • slotCoefficients slot D τ u weight v b) :=
    funext fun f => (slotNode_symbol slot q M (slotCoefficients slot D τ u weight v) 1 f).symm
  rw [hphase]
  exact simplexJoint τ hd full m L J v pattern χ hχ μ M D q hDM hB hM hD hH hr
    (slotCoefficients slot D τ u weight v) 1
    (fun _ => slotCoefficients_phase slot q M D τ u weight v hDM ζ hζ hu)
    (fun i j => (one_mul (τ (v i j))).symm) hroot den hden hb hall

end Q484.Smooth
