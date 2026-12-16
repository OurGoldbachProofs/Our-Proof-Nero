import Q484.Smooth.RegisterSpectator
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout

/-- The spectator can carry a direct-sum projector. Only the increments
    of the offsets along the permutation must be independent of it. -/
theorem curve_window_recurrence {R Y I T : Type*} [Fintype R] [DecidableEq R]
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
    (perm : Equiv.Perm T) (phase : T → ℂ) (direction : Fin d → ℂ)
    (hphase : ∀ t, phase (perm t) = Complex.exp (θ t + φ t (-u)))
    (hdir : ∀ t, direction = w t + z t (-u))
    (i : I) (x : Y × (R → Fin N)) (hx : x.2 ∉ crossingRows N (-u)) :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
    let b := stationJetCoeff phase (fun _ => direction)
    C i (registerPerm N Y u x) = (shiftedJet S e p (fun t => b (perm t)) * C) i x := by
  intro C b
  have h : (fun t => b (perm t)) = stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u)) := by
    funext t β
    simp only [b, stationJetCoeff, hphase t, hdir t]
  rw [h]
  exact registerSpectator u S hS e p φ z c φ₀ z₀ θ w hφ hz hc hθ hw i x hx

end Q484.JointCrystal
