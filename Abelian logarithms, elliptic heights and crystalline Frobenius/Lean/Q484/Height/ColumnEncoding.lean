import Q484.Height.ColumnProduct
import Q484.Height.ColumnReduction

namespace Q484.Height
open Q484.Crystal
noncomputable section

variable {I : Type} [LinearOrder I] {N : ℕ}

theorem columnSplit_encode {E : Type} [AddCommGroup E] (P Q : E) (hQ : N • Q = P)
    (b : killedBy N E ≃+ TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N) :
    columnEncode 1 P Q hQ b x =
      (markedCoordinates N P Q hQ).symm
        ((columnSplit I N x).1.1, b.symm (columnSplit I N x).1.2) := by
  simp only [columnEncode, Int.cast_one, neg_one_mul]
  rfl

end
end Q484.Height

