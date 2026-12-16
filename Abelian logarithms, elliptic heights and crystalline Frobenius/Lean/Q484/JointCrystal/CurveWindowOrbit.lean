import Q484.Smooth.OrbitRegister
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout

/-- The spectator can carry a direct-sum projector. Only the increments
    of the offsets along the permutation must be independent of it. -/
theorem curve_window_orbit {R Y I T K : Type*} [Field K] [Fintype Y] [DecidableEq Y] [DecidableEq I] [Fintype T] [Fintype R] [DecidableEq R]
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
    (D : Matrix (Y × (R → Fin N)) I ℂ) {ε ρ : ℝ} :
    let C := stationColumn e
      (fun t (y : Y × (R → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
    let b := stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u))
    let P := C * blockShiftLetter N Y u * D
    C * D = 1 →
    (((Q - P).rank + (bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card) : ℕ) : ℝ) ≤ ρ →
    (∃ L E : Matrix I I ℂ, Z.map τ = shiftedJet S e p b + L + E ∧
      L.rank ≤ bad.card * S.card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∃ E : Matrix I I ℂ, ((Q - E).rank : ℝ) ≤ ρ ∧ ∀ i j, ‖E i j - τ (Z i j)‖ ≤ ε := by
  intro C b P hcd hρ hs
  let B := ∑ i, ∑ j, ‖P i j‖
  have hp (i j : I) : ‖P i j‖ ≤ B := by
    refine (Finset.single_le_sum (f := fun k => ‖P i k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun l => ∑ k, ‖P l k‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨L,E,he,hl,_,herr⟩ := orbitRegister u S hS e p φ z c φ₀ z₀ θ w hφ hz hc hθ hw
    Z τ (bad.card * S.card) D hcd hp hs
  refine ⟨P + L, ?_, ?_⟩
  · have hneg : (-L).rank ≤ L.rank := by
      simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) L
    rw [show Q - (P + L) = (Q - P) + -L by abel]
    exact le_trans (Nat.cast_le.mpr ((Q484.Tensor.rankSumBound (Q - P) (-L)).trans
      (Nat.add_le_add le_rfl (hneg.trans hl)))) hρ
  · intro i j
    change ‖(P + L) i j - (Z.map τ) i j‖ ≤ ε
    change Z.map τ = P + L + E at he
    rw [he, Matrix.add_apply (P + L) E, show (P + L) i j - ((P + L) i j + E i j) = -E i j by abel, norm_neg]
    exact herr i j

end Q484.JointCrystal

