import Q484.Tensor.SliceReal
import Q484.Tensor.AssignedOrder
import Q484.Upper.GridIndex

namespace Q484.Tensor
open Q484.Smooth Q484.Upper Q484.Criterion
noncomputable section

/-- From the upper-bound convention (input first) to the station
convention (output first), with the same bit order in all three slots. -/
def actualGridIndex (H m N s : ℕ) :
    Entry (m*s) (Fintype.card (sliceData H m N s)) ≃
      Entry (m*s) (Fintype.card (sliceData H m N s)) :=
  (gridIndex (reversedBits (m*s)) (Fintype.equivFin (sliceData H m N s)).symm).trans
    (sliceCoords H m N s).symm

variable {H m N s : ℕ}

theorem sliceBits_symm_reversed (w : Fin (m*s) → Fin 2) :
    (sliceBits m s).symm (reversedBits (m*s) w) = fun j => w j.rev := by
  apply (sliceBits m s).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem sliceCoords_actualGridIndex
    (j : Entry (m*s) (Fintype.card (sliceData H m N s))) :
    sliceCoords H m N s (actualGridIndex H m N s j) =
      gridIndex (reversedBits (m*s)) (Fintype.equivFin (sliceData H m N s)).symm j :=
  (sliceCoords H m N s).apply_symm_apply _

theorem actualGridIndex_apply
    (j : Entry (m*s) (Fintype.card (sliceData H m N s))) :
    actualGridIndex H m N s j =
      (![ (sliceBits m s).symm (reversedBits (m*s) (j.1 0)),
          (sliceBits m s).symm (reversedBits (m*s) (j.1 2)),
          (sliceBits m s).symm (reversedBits (m*s) (j.1 1)) ],
       ![j.2 1, j.2 0]) := by
  apply (sliceCoords H m N s).injective
  rw [sliceCoords_actualGridIndex]
  simp [sliceCoords]
  rfl

theorem stationIdentity_actualGridIndex
    (j : Entry (m*s) (Fintype.card (sliceData H m N s))) :
    stationIdentity (actualGridIndex H m N s j).1 (actualGridIndex H m N s j).2 =
      identityEntry (m*s) (Fintype.card (sliceData H m N s)) j := by
  rw [← sliceIdentity (H := H) (m := m) (N := N) (s := s)]
  change exactTest N s m H (sliceCoords H m N s (actualGridIndex H m N s j)) = _
  rw [sliceCoords_actualGridIndex]
  exact congrFun (gridIndex_exact (reversedBits (m*s))
    (Fintype.equivFin (sliceData H m N s)).symm) j

theorem sliceStation_actualGridIndex {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (j : Entry (m*s) (Fintype.card (sliceData H m N s))) :
    sliceStation ops out input (actualGridIndex H m N s j).1 (actualGridIndex H m N s j).2 =
      sliceK ops word out input
        (gridIndex (reversedBits (m*s)) (Fintype.equivFin (sliceData H m N s)).symm j) := by
  rw [sliceStation_eq]
  exact congrArg (sliceK ops word out input) (sliceCoords_actualGridIndex j)

end
end Q484.Tensor
