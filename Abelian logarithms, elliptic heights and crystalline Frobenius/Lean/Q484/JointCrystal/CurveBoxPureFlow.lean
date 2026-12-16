import Q484.JointCrystal.CurveBoxFlow

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem curveBoxPeriod_cancel (Ω U : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (y z : Fin 2 → ℂ) :
    Ω *ᵥ (fun a => y a + (U *ᵥ z) a / (2 * Real.pi * Complex.I)) = Ω *ᵥ y + z := by
  have hn : 2 * Real.pi * Complex.I ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (fun a => y a + (U *ᵥ z) a / (2 * Real.pi * Complex.I)) =
      y + (2 * Real.pi * Complex.I)⁻¹ • (U *ᵥ z) := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he, mulVec_add, mulVec_smul, mulVec_mulVec, hu, smul_mulVec, one_mulVec,
    inv_smul_smul₀ hn]

theorem curveBoxPureFlow (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (x z : Fin d → ℂ) (b : Fin 2) :
    let y := x + ∑ i, z i • symbolDirections (curveBoxBasis h U B m c) i
    Ω *ᵥ (fun a => y (h.symm (.moving a b))) =
      Ω *ᵥ (fun a => x (h.symm (.moving a b))) + B *ᵥ (fun a => z (h.symm (.moving a b))) ∧
    Ω *ᵥ (fun a => y (h.symm (.fixed a b))) =
      Ω *ᵥ (fun a => x (h.symm (.fixed a b))) + (fun a => z (h.symm (.fixed a b))) := by
  dsimp only
  simp only [curveBoxFlow]
  exact ⟨curveBoxPeriod_cancel Ω U hu _ _, curveBoxPeriod_cancel Ω U hu _ _⟩

end
end Q484.JointCrystal

