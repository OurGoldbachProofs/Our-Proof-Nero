import Q484.Smooth.StationRecur
import Q484.Smooth.ShiftLetters

namespace Q484.Smooth
open Q484.Arch Q484.Readout

variable {R Y I T : Type*} [Fintype R] [DecidableEq R] {N d : ℕ} [NeZero N]

def registerLift (x : Y × (R → Fin N)) : R → ℤ := fun j => (x.2 j).val

theorem registerLift_perm (u : R → ℤ) (x : Y × (R → Fin N))
    (hx : x.2 ∉ crossingRows N (-u)) :
    registerLift (registerPerm N Y u x) = (-u) + registerLift x := by
  funext j
  exact (shiftLetters_inside (-u) x.2 hx j).trans (add_comm _ _)

/-- The inverse register permutation subtracts the shift. The two
    additive characters may have label-dependent constant terms. -/
theorem registerRecur [Fintype I] [DecidableEq T]
    (u : R → ℤ) (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (φ : T → (R → ℤ) →+ ℂ) (z : T → (R → ℤ) →+ (Fin d → ℂ))
    (φ₀ : T → ℂ) (z₀ : T → Fin d → ℂ)
    (hφ : ∀ t, φ (p t) = φ t) (hz : ∀ t, z (p t) = z t)
    (i : I) (x : Y × (R → Fin N)) (hx : x.2 ∉ crossingRows N (-u)) :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) => Complex.exp (φ₀ t + φ t (registerLift y)))
      (fun t y => z₀ t + z t (registerLift y))
    let b := stationJetCoeff
      (fun t => Complex.exp (φ₀ (p t) - φ₀ t + φ t (-u)))
      (fun t => z₀ (p t) - z₀ t + z t (-u))
    C i (registerPerm N Y u x) = (shiftedJet S e p b * C) i x := by
  intro C b
  refine stationRecur_exp u S hS e p
    (fun t (y : Y × (R → Fin N)) => φ₀ t + φ t (registerLift y))
    (fun t y => z₀ t + z t (registerLift y))
    (fun t => φ₀ (p t) - φ₀ t + φ t (-u))
    (fun t => z₀ (p t) - z₀ t + z t (-u)) ?_ ?_ i x hx
  · intro t y hy
    obtain ⟨a, rfl⟩ := p.surjective t
    rw [p.symm_apply_apply, hφ a, registerLift_perm u y hy, map_add]
    abel
  · intro t y hy
    obtain ⟨a, rfl⟩ := p.surjective t
    rw [p.symm_apply_apply, hz a, registerLift_perm u y hy, map_add]
    abel

end Q484.Smooth
