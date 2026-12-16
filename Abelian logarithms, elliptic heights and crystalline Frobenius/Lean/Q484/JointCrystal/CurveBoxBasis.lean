import Q484.JointCrystal.JetUnit
import Q484.Height.Heisenberg
import Q484.Smooth.GlobalCosetDirection
import Q484.Readout.Functional

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.Smooth
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

def curveBoxBasis : Matrix (Fin d) (Fin d) ℂ :=
  ((periodMatrix U * jetMatrix B m c).submatrix h h)ᵀ

theorem curveBoxBasis_unit (hU : U.det ≠ 0) (hB : B.det ≠ 0) :
    IsUnit (curveBoxBasis h U B m c).det := by
  rw [curveBoxBasis, det_transpose, Matrix.det_submatrix_equiv_self h, det_mul]
  exact (periodMatrix_unit U hU).mul (jetMatrix_unit B m c hB)

theorem curveBoxBasis_direction :
    (curveBoxBasis h U B m c)ᵀ *ᵥ (jetDirection I (PairIndex I) ℂ ∘ h) =
      rawFrame U B m ∘ h := by
  rw [curveBoxBasis, transpose_transpose, ← jetDirection_image U B m c, mulVec_mulVec]
  funext i
  exact Equiv.sum_comp h (fun j =>
    (periodMatrix (ι := I) (κ := PairIndex I) U * jetMatrix B m c :
      Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) ℂ) (h i) j *
      jetDirection I (PairIndex I) ℂ j)

theorem curveBoxBasis_transform (k : ℕ) :
    globalFullTransform (fun _ : Fin k => curveBoxBasis h U B m c)
      (Q484.Readout.pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)) =
      Q484.Readout.pureCoordinates k (rawFrame U B m ∘ h) := by
  funext g
  have eq := globalFullTransform_pure (fun _ : Fin k => curveBoxBasis h U B m c)
    (fun _ => jetDirection I (PairIndex I) ℂ ∘ h) g
  simp only [curveBoxBasis_direction] at eq
  exact eq

end
end Q484.JointCrystal
