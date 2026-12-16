import Q484.Smooth.GlobalShiftIdeal
import Q484.Arch.GridJet
import Q484.FourierCut.GridLift
import Q484.FourierCut.ComplexJets

namespace Q484.Smooth
open Q484.Arch Q484.FourierCut Matrix
noncomputable section

variable {G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    {d N : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)

section
variable (χ : G → G →* Kˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (M : Matrix (Fin d) (Fin d) ℂ)

def fourierRegisterMode (u : Fin d → ℤ) :=
  globalShiftLetter J
    (fun g => τ (globalShiftChar χ q hq (fun i => (u i : ZMod N)) g : K))
    (M *ᵥ (fun i => (u i : ℂ)))

def fourierRegister (L : ℕ) (c : (Fin d → ℤ) → ℂ) :=
  ∑ u ∈ retainedModes d L, c u • fourierRegisterMode τ J χ q hq M u

theorem fourierRegister_eq (L : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : G → Fin d → Fin N) (v : Fin d → Fin d → ℂ)
    (hphase : ∀ g (u : Fin d → ℤ), realPhase (gridPoint (x g)) u =
      τ (globalShiftChar χ q hq (fun i => (u i : ZMod N)) g : K))
    (hsymbol : ∀ u : Fin d → ℤ, complexSymbol v axisFrequency u =
      M *ᵥ (fun i => (u i : ℂ))) :
    fourierRegister τ J χ q hq M L c =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G)
        (gridFourier L (fun g u => c u * realPhase (gridPoint (x g)) u)
          (complexSymbol v axisFrequency)) := by
  ext y z : 1
  simp only [fourierRegister, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    fourierRegisterMode, globalShiftLetter, shiftedJet, Matrix.of_apply,
    Equiv.refl_apply]
  simp [stationJetCoeff, gridFourier, hphase, hsymbol, mul_assoc]

end

variable {α β : Type} {k : ℕ}
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d)

/-- Positive frequency corresponds to the negative parameter of the shift. -/
theorem fourierRegisterMode_globalShiftIdeal (u : Fin k → ℤ) (r : α × β) :
    fourierRegisterMode τ J (χ r) (q r) (hq r) (M r)
      (fun i => u (e.symm (r.1,r.2,i))) =
        globalShiftIdeal τ J χ q hq M e (-u) r := by
  simp only [fourierRegisterMode, globalShiftIdeal, Pi.neg_apply, Int.cast_neg, neg_neg]

theorem fourierRegister_globalShiftIdeal (r : α × β) (L : ℕ) (c : (Fin d → ℤ) → ℂ)
    (b : (Fin d → ℤ) → Fin k → ℤ)
    (hb : ∀ u i, b u (e.symm (r.1,r.2,i)) = u i) :
    fourierRegister τ J (χ r) (q r) (hq r) (M r) L c =
      ∑ u ∈ retainedModes d L, c u • globalShiftIdeal τ J χ q hq M e (-(b u)) r := by
  unfold fourierRegister
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← fourierRegisterMode_globalShiftIdeal τ J χ q hq M e (b u) r]
  simp only [hb]

end
end Q484.Smooth


