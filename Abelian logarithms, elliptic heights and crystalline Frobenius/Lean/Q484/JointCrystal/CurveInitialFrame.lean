import Q484.JointCrystal.CurveInitial

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

theorem curve_rawFrame_pure (U D : Matrix (Fin 2) (Fin 2) ℂ) (m : MarkIndex I J → ℂ) :
    ∀ t, pureColumn t → rawFrame U D m t = unmarkedColumns (U * D) U t := by
  intro t ht
  cases t <;> first | rfl | exact False.elim ht

theorem physical_of_curveRawFrame (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveInitialInput e₀ mp B U (rawFrame U D m)) : PhysicalByDegree mp B U :=
  physical_of_curveInitial e₀ mp B U (U * D) _ (by rw [Matrix.det_mul, hd, mul_one])
    hu (curve_rawFrame_pure U D m) data

end Q484.JointCrystal
