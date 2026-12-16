import Q484.FourierCut.GridShiftPhase
import Q484.Readout.ShiftPhysical
import Q484.FourierCut.Polynomial

namespace Q484.FourierCut
open Q484.Readout Q484.Main Q484.Smooth Matrix Q484.Arch UnitAddTorus
open scoped Fin.CommRing
noncomputable section

variable {d n N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] [Module ℂ V]

def symbolDirections (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℂ :=
  M i j / (2 * Real.pi * Complex.I)

theorem symbolDirections_mulVec (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℤ) :
    complexSymbol (symbolDirections M) axisFrequency b =
      M *ᵥ (fun j => (b j : ℂ)) := by
  funext i
  rw [complexSymbol_axisFrequency, Finset.mul_sum]
  change _ = ∑ j, M i j * (b j : ℂ)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero
  rw [symbolDirections, ← mul_assoc, mul_div_cancel₀ _ hn]

variable (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

set_option maxHeartbeats 2000000 in
theorem grid_physical_mode (x : FullGrid (Fin n) N)
    (b : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ)
    (k : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℕ) :
    realPhase (gridPoint (flattenOne n N x)) b *
      (∏ i, complexSymbol (symbolDirections (shiftBasisMatrix (flattenShift n) period t mark))
        axisFrequency b i ^ k i / ((k i).factorial : ℂ)) =
      physicalJet (flattenShift n) period t mark b x k := by
  rw [realPhase_shift, symbolDirections_mulVec, shiftBasisMatrix, shiftDirection_mulVec]
  rfl

end
end Q484.FourierCut
