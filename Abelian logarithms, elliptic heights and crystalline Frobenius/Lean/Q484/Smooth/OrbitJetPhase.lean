import Q484.Smooth.JetPhaseIdentify
import Q484.Smooth.JetCoefficients
import Q484.Smooth.OrbitJetRank

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

set_option maxHeartbeats 4200000 in
theorem orbitJetPhase {σ B F R α K : Type*} [Field K] [CharZero K] (τ : K →+* ℂ)
    [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    [Fintype R] [DecidableEq R] [Fintype α] {d J : ℕ}
    (full : Finset σ) (m L : ℕ) (hd : 0 < d)
    (v : α → σ → K) (w : α → R → List (Fin d)) (hw : ∀ i r, (w i r).length ≤ 1)
    (χ : Matrix B F ℂ) (z : F → R → Fin d → ℂ) (q : F → ℂ × (σ → ℂ))
    (hq : ∀ f, (q f).2 = ∑ i, (∏ r, ((w i r).map (z f r)).prod) • (fun j => τ (v i j))) :
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    ∀ (G : A → Matrix B B K)
      (C : Matrix ((A × B) × (R → JetIndex d J)) (A × F) ℂ)
      (D : Matrix (A × F) ((A × B) × (R → JetIndex d J)) ℂ),
      C * D = 1 →
      (∀ y a x, C (y,a) x = ((1 : Matrix A A ℂ) ⊗ₖ χ) y x * tensorJetColumn J (z x.2) a) →
      (∀ a b f, ((G a).map τ * χ) b f = Complex.exp (q f).1 * χ b f) →
      let Z := finiteJetK (R → JetIndex d J) G * jetSeriesK T
        (∑ i, (retainedPhaseK full m L (v i) ⊗ₖ (1 : Matrix B B K)) ⊗ₖ tensorJetWord K J (w i))
      J * (Z.map τ - C * Matrix.blockDiagonal (fun f => phaseAction full m L (q f)) * D).rank ≤
        Fintype.card R * d * T * Fintype.card ((A × B) × (R → JetIndex d J)) := by
  intro A T G C D hcd hC hG Z
  let M := fun f => ∑ i, (∏ r, ((w i r).map (z f r)).prod) •
    (retainedPhaseK full m L (v i)).map τ
  have hM : ∀ f, M f = retainedMatrix full m L (polyMul (phaseLinear (q f).2)) := by
    intro f
    rw [hq f]
    exact retainedPhaseK_map_sum full m L τ (fun i => ∏ r, ((w i r).map (z f r)).prod) v
  rw [← jetPhaseIdentify full m L q M (fun _ f => Complex.exp (q f).1) (fun _ _ => rfl) hM]
  exact orbitJetRank τ T hd (fun i => retainedPhaseK full m L (v i)) w hw χ z G
    (fun _ f => Complex.exp (q f).1) hG C D hcd hC

end Q484.Smooth
