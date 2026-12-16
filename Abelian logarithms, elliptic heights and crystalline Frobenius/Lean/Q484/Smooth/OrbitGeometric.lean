import Q484.Smooth.OrbitRegister
import Q484.Readout.OrbitLetter
import Q484.Smooth.OrbitShift

namespace Q484.Smooth
open Q484.Arch Q484.Readout

/-- The spectator can carry a direct-sum projector. Only the increments
    of the offsets along the permutation must be independent of it. -/
theorem orbitGeometric {R Y I T K : Type} [Field K] [Fintype Y] [DecidableEq Y] [DecidableEq I] [Fintype T] [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq T] {N d : ℕ} [NeZero N]
    (u : R → ℤ) (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (φ : T → (R → ℤ) →+ ℂ) (z : T → (R → ℤ) →+ (Fin d → ℂ))
    (c φ₀ : T → Y → ℂ) (z₀ : T → Y → Fin d → ℂ)
    (θ : T → ℂ) (w : T → Fin d → ℂ)
    (hφ : ∀ t, φ (p t) = φ t) (hz : ∀ t, z (p t) = z t)
    (hc : ∀ t y, c (p t) y = c t y)
    (hθ : ∀ t y, φ₀ (p t) y - φ₀ t y = θ t)
    (hw : ∀ t y, z₀ (p t) y - z₀ t y = w t)
    (Φ : Equiv.Perm T) (a : T → (Fin d → ℕ) → K) (a₀ : T → (Fin d → ℕ) → ℂ)
    (τ ψ : K →+* ℂ) (cost : ℕ) (he : ∀ x k, ψ (a x k) = τ (a (Φ x) k))
    (D : Matrix (Y × (R → Fin N)) I ℂ) {B ε : ℝ} :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
    let b := stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u))
    let P := C * blockShiftLetter N Y u * D
    C * D = 1 →
    (∀ i j, ‖P i j‖ ≤ B) →
    (∀ t k, a₀ (Φ t) k = b t k) →
    (∃ L E : Matrix I I ℂ, (shiftedJet S e p a).map τ = shiftedJet S e p a₀ + L + E ∧
      L.rank ≤ cost ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∃ L E : Matrix I I ℂ, (shiftedJet S e p a).map ψ = P + L + E ∧
      L.rank ≤ cost + Fintype.card Y * (crossingRows N (-u)).card ∧
      (∀ i j, ‖P i j‖ ≤ B) ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro C b P hcd hp hb hs
  obtain ⟨L,E,h,hl,hε⟩ := hs
  have hr := Q484.Readout.orbitLetter S e Φ p a a₀ τ ψ he L E h hl hε
  rw [show (fun x => a₀ (Φ x)) = b from funext fun t => funext (hb t)] at hr
  exact orbitRegister u S hS e p φ z c φ₀ z₀ θ w hφ hz hc hθ hw
    (shiftedJet S e p a) ψ cost D hcd hp hr

end Q484.Smooth
