import Q484.Smooth.RegisterRecur

namespace Q484.Smooth
open Q484.Arch Q484.Readout

/-- The spectator can carry a direct-sum projector. Only the increments
    of the offsets along the permutation must be independent of it. -/
theorem registerSpectator {R Y I T : Type*} [Fintype R] [DecidableEq R]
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
    (i : I) (x : Y × (R → Fin N)) (hx : x.2 ∉ crossingRows N (-u)) :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
    let b := stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u))
    C i (registerPerm N Y u x) = (shiftedJet S e p b * C) i x := by
  intro C b
  refine stationRecur u S hS e p
    (fun t (y : Y × (R → Fin N)) =>
      c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
    (fun t y => z₀ t y.1 + z t (registerLift y))
    (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u)) ?_ ?_ i x hx
  · intro t y hy
    obtain ⟨a, rfl⟩ := p.surjective t
    rw [p.symm_apply_apply, hφ a, registerLift_perm u y hy, map_add,
      show (registerPerm N Y u y).1 = y.1 from rfl, hc a y.1,
      show φ₀ (p a) y.1 + (φ a (-u) + φ a (registerLift y)) =
        θ a + φ a (-u) + (φ₀ a y.1 + φ a (registerLift y)) by
          rw [← hθ a y.1]; abel,
      Complex.exp_add (θ a + φ a (-u))]
    ac_rfl
  · intro t y hy
    obtain ⟨a, rfl⟩ := p.surjective t
    rw [p.symm_apply_apply, hz a, registerLift_perm u y hy, map_add,
      show (registerPerm N Y u y).1 = y.1 from rfl, ← hw a y.1]
    abel

end Q484.Smooth
