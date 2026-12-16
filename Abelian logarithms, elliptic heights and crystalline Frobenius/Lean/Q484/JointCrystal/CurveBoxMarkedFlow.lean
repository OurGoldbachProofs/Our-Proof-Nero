import Q484.JointCrystal.CurveBoxPureFlow

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem curveBoxMarkedFlow (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (x z : Fin d → ℂ) (i : I) (j : PairIndex I) (b : Fin 2 → ℂ) (b' : ℂ) :
    let y := x + ∑ a, z a • symbolDirections (curveBoxBasis h U B m c) a
    y (h.symm .scalar) • b + Ω *ᵥ (fun a => y (h.symm (.log i a))) =
      (x (h.symm .scalar) • b + Ω *ᵥ (fun a => x (h.symm (.log i a)))) +
      (z (h.symm .scalar) • b + B *ᵥ (fun a => z (h.symm (.log i a)) +
        z (h.symm .scalar) * m (.inl (i,a)))) ∧
    y (h.symm .scalar) * b' + (2 * Real.pi * Complex.I) * y (h.symm (.center j)) =
      (x (h.symm .scalar) * b' + (2 * Real.pi * Complex.I) * x (h.symm (.center j))) +
      (z (h.symm .scalar) * b' + z (h.symm (.center j)) + c (logPart (z ∘ h.symm)) j +
        z (h.symm .scalar) * m (.inr j)) := by
  dsimp only
  rw [curveBoxFlow_scalar h U B m c hdet]
  constructor
  · simp only [curveBoxFlow, add_smul]
    refine (congrArg (fun v => (x (h.symm .scalar) • b + z (h.symm .scalar) • b) + v) (curveBoxPeriod_cancel Ω U hu (fun a => x (h.symm (.log i a)))
      (B *ᵥ (fun a => z (h.symm (.log i a)) + z (h.symm .scalar) * m (.inl (i,a)))))).trans ?_
    abel
  · rw [curveBoxFlow]
    have hn : 2 * Real.pi * Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [mul_add (2 * Real.pi * Complex.I), mul_div_cancel₀ _ hn]
    simp only [periodMap, jetMap, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    ring

end
end Q484.JointCrystal

