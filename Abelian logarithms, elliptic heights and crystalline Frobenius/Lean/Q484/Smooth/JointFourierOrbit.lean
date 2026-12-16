import Q484.Smooth.JointLift
import Q484.Smooth.JetFourierPhase
import Q484.Smooth.OrbitJetPhase

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 4200000 in
theorem jointFourierOrbit {σ G F R α K : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype α]
    (full : Finset σ) (m L J : ℕ)
    (χ : R → F → G →* ℂˣ) (x : R → F → ℂ) (D : R → Matrix F (Fin J × G) ℂ)
    (hda : ∀ r, D r * sampleForward (χ r) (x r) J = 1)
    (had : ∀ r, sampleForward (χ r) (x r) J * D r = 1)
    (v : α → σ → K) (w : α → R → List (Fin 1)) (hw : ∀ i r, (w i r).length ≤ 1)
    {C : Type*} [Fintype C] (ρ : C → (R → G) →* Kˣ) (hρ : Function.Injective ρ)
    (μ : C → K) (p : (R → F) → C) (q : (R → F) → ℂ × (σ → ℂ))
    (hU : ∀ b f, jointCharacter χ b f = τ (ρ (p f) b : K))
    (hχ : ∀ f, τ (μ (p f)) = Complex.exp (q f).1)
    (hq : ∀ f, (q f).2 = ∑ i, (∏ r, ((w i r).map (fun _ => x r (f r))).prod) •
      (fun j => τ (v i j))) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let Z := finiteJetK (R → JetIndex 1 J) (fun _ : A => jetFourierPhase ρ μ) * jetSeriesK T
      (∑ i, (retainedPhaseK full m L (v i) ⊗ₖ (1 : Matrix (R → G) (R → G) K)) ⊗ₖ
        tensorJetWord K J (w i))
    J * (Z.map τ - jointLiftC A χ x J *
      Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * jointLiftD A D).rank ≤
      Fintype.card R * 1 * T * Fintype.card ((A × (R → G)) × (R → JetIndex 1 J)) := by
  intro A T Z
  refine orbitJetPhase τ full m L (by decide : 0 < 1) v w hw (jointCharacter χ)
    (fun f r _ => x r (f r)) q hq (fun _ => jetFourierPhase ρ μ)
    (jointLiftC A χ x J) (jointLiftD A D) (jointLift A χ x D hda had).1
    (jointLiftColumn A χ x J) ?_
  intro a b f
  rw [← hχ]
  exact jetFourierPhase_map τ ρ hρ μ (jointCharacter χ) p hU b f

end Q484.Smooth
