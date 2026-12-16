import Q484.Smooth.JetRecur
import Q484.Smooth.StationJet

namespace Q484.Smooth
open Q484.Arch Q484.Readout

noncomputable def stationColumn {X I T : Type*} {d : ℕ} {S : Finset (Fin d → ℕ)}
    (e : I ≃ T × ↥S) (χ : T → X → ℂ) (z : T → X → Fin d → ℂ) : Matrix I X ℂ :=
  Matrix.of fun i x => χ (e i).1 x * ∏ j,
    z (e i).1 x j ^ ((e i).2.val j) / (((e i).2.val j).factorial : ℂ)

noncomputable def stationJetCoeff {T : Type*} {d : ℕ} (ψ : T → ℂ)
    (w : T → Fin d → ℂ) (t : T) (β : Fin d → ℕ) : ℂ :=
  ψ t * ∏ j, w t j ^ β j / ((β j).factorial : ℂ)

variable {R Y I T : Type*} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq T] {N d : ℕ} [NeZero N]
    (u : R → ℤ) (S : Finset (Fin d → ℕ)) (hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S)
    (e : I ≃ T × ↥S) (p : Equiv.Perm T)

include hS

theorem stationRecur (χ : T → Y × (R → Fin N) → ℂ)
    (z : T → Y × (R → Fin N) → Fin d → ℂ) (ψ : T → ℂ) (w : T → Fin d → ℂ)
    (hχ : ∀ t (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      χ t (registerPerm N Y u x) = ψ (p.symm t) * χ (p.symm t) x)
    (hz : ∀ t (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      z t (registerPerm N Y u x) = w (p.symm t) + z (p.symm t) x)
    (i : I) (x : Y × (R → Fin N)) (hx : x.2 ∉ crossingRows N (-u)) :
    stationColumn e χ z i (registerPerm N Y u x) =
      (shiftedJet S e p (stationJetCoeff ψ w) * stationColumn e χ z) i x := by
  refine Eq.trans ?_ (jetRecur S hS e p χ z ψ w i x).symm
  simp only [stationColumn, Matrix.of_apply, hχ (e i).1 x hx, hz (e i).1 x hx, Pi.add_apply]
  rw [mul_comm (ψ _) (χ _ _)]

theorem stationRecur_exp (φ : T → Y × (R → Fin N) → ℂ)
    (z : T → Y × (R → Fin N) → Fin d → ℂ) (θ : T → ℂ) (w : T → Fin d → ℂ)
    (hφ : ∀ t (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      φ t (registerPerm N Y u x) = θ (p.symm t) + φ (p.symm t) x)
    (hz : ∀ t (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      z t (registerPerm N Y u x) = w (p.symm t) + z (p.symm t) x)
    (i : I) (x : Y × (R → Fin N)) (hx : x.2 ∉ crossingRows N (-u)) :
    stationColumn e (fun t y => Complex.exp (φ t y)) z i (registerPerm N Y u x) =
      (shiftedJet S e p (stationJetCoeff (fun t => Complex.exp (θ t)) w) *
        stationColumn e (fun t y => Complex.exp (φ t y)) z) i x := by
  refine stationRecur u S hS e p (fun t y => Complex.exp (φ t y)) z
    (fun t => Complex.exp (θ t)) w ?_ hz i x hx
  intro t y hy
  rw [hφ t y hy, Complex.exp_add]

end Q484.Smooth
