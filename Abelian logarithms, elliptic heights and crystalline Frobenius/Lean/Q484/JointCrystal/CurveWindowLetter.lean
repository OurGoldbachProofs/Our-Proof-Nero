import Q484.Smooth.OrbitRegister
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout

/-- The spectator can carry a direct-sum projector. Only the increments
    of the offsets along the permutation must be independent of it. -/
theorem curve_window_letter {R Y I T K : Type*} [Field K] [Fintype Y] [DecidableEq Y] [DecidableEq I] [Fintype T] [Fintype R] [DecidableEq R]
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
    (Z : Matrix I I K) (τ : K →+* ℂ) (bad : Finset T) (Q : Matrix I I ℂ)
    (D : Matrix (Y × (R → Fin N)) I ℂ) {ε : ℝ} {r : ℕ} :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
    let b := stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u))
    let P := C * blockShiftLetter N Y u * D
    C * D = 1 →
    Q = P →
    bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card ≤ r →
    (∃ L E : Matrix I I ℂ, Z.map τ = shiftedJet S e p b + L + E ∧
      L.rank ≤ bad.card * S.card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∃ L E : Matrix I I ℂ, Z.map τ = Q + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  intro C b P hcd hQ hr hs
  let B := ∑ i, ∑ j, ‖P i j‖
  have hp (i j : I) : ‖P i j‖ ≤ B := by
    refine (Finset.single_le_sum (f := fun k => ‖P i k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun l => ∑ k, ‖P l k‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨L,E,he,hl,_,herr⟩ := orbitRegister u S hS e p φ z c φ₀ z₀ θ w hφ hz hc hθ hw
    Z τ (bad.card * S.card) D hcd hp hs
  rw [hQ]
  exact ⟨L,E,he,hl.trans hr,herr⟩

end Q484.JointCrystal
