import Q484.JointCrystal.CurveBoxBasis
import Q484.FourierCut.GridPhysical

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem curveBoxFlow (x z : Fin d → ℂ) (a : Col I (PairIndex I)) :
    (x + ∑ i, z i • symbolDirections (curveBoxBasis h U B m c) i) (h.symm a) =
      x (h.symm a) + periodMap U (jetMap B m c (z ∘ h.symm)) a /
        (2 * Real.pi * Complex.I) := by
  rw [Pi.add_apply, Finset.sum_apply]
  congr 1
  have hx : periodMap U (jetMap B m c (z ∘ h.symm)) =
      (periodMatrix U * jetMatrix B m c) *ᵥ (z ∘ h.symm) := by
    rw [← mulVec_mulVec, periodMatrix, jetMatrix, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
  rw [hx, mulVec, dotProduct, ← Equiv.sum_comp h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, symbolDirections, curveBoxBasis, transpose_apply,
    submatrix_apply, Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
  ring

theorem curveBoxFlow_scalar (hU : U.det = 2 * Real.pi * Complex.I) (x z : Fin d → ℂ) :
    (x + ∑ i, z i • symbolDirections (curveBoxBasis h U B m c) i) (h.symm .scalar) =
      x (h.symm .scalar) + z (h.symm .scalar) := by
  rw [curveBoxFlow]
  change _ + U.det * z (h.symm .scalar) / _ = _
  rw [hU, mul_div_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)) Complex.I_ne_zero

end
end Q484.JointCrystal
