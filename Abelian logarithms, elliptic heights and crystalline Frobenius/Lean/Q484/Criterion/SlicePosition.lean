import Q484.Criterion.NaturalEvaluation
import Q484.Spectral.WeightedChain
import Q484.Spectral.Sites

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth
noncomputable section

def sliceInput (H m N s : ℕ) (j : SliceSlot H m N s) :
    EndIndex (m*s) (Fintype.card (sliceData H m N s)) :=
  ((sliceBits m s).symm j.1.2.2, Fintype.equivFin _ j.1.2.1)

def sliceOutput (H m N s : ℕ) (j : SliceSlot H m N s) :
    EndIndex (m*s) (Fintype.card (sliceData H m N s)) :=
  ((sliceBits m s).symm j.2.2, Fintype.equivFin _ j.2.1)

def sliceWord (H m N s : ℕ) (j : SliceSlot H m N s) : Fin (m*s) → Fin 2 :=
  (sliceBits m s).symm j.1.1

theorem slicePosition_group (H m N s t : ℕ)
    (u : ∀ a, siteBasis (m*s) (Fintype.card (sliceData H m N s)) t a) (i : Fin t) :
    let j := slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm u) i
    sliceInput H m N s j = u (.inl 0) i ∧ sliceOutput H m N s j = u (.inl 1) i ∧
      sliceWord H m N s j = fun a => u (.inr a) i := by
  change ((sliceBits m s).symm (sliceBits m s (u (.inl 0) i).1),
      Fintype.equivFin _ ((Fintype.equivFin (sliceData H m N s)).symm (u (.inl 0) i).2)) =
        u (.inl 0) i ∧
    ((sliceBits m s).symm (sliceBits m s (u (.inl 1) i).1),
      Fintype.equivFin _ ((Fintype.equivFin (sliceData H m N s)).symm (u (.inl 1) i).2)) =
        u (.inl 1) i ∧
    (sliceBits m s).symm (sliceBits m s (fun a => u (.inr a) i)) = fun a => u (.inr a) i
  simp

end
end Q484.Criterion
