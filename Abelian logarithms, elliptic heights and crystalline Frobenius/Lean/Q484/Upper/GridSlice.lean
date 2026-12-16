import Q484.Upper.GridIndex
import Q484.Upper.FieldSlice

namespace Q484.Upper
open Q484.Smooth
variable {K X L : Type} [Field K] [Fintype X] [DecidableEq X]
    {N s m H d : ℕ}

def gridEnd (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s) (p : ChainEnd (m*s) d) : sliceEndpoint H m N s :=
  (e p.2, w p.1)

theorem grid_fieldArray (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (U : L → Matrix X X K) (terms : Fin (m*s) × Bool → List (K × List L))
    (C : Fin (m*s) × Bool → Matrix X X K)
    (out : Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K) (j : Entry (m*s) d) :
    sliceK ((fun a => fieldStation U (terms a)) + C) word out input (gridIndex w e j) =
      fieldArray U terms C (word ∘ w) (out.submatrix (gridEnd w e) id)
        (input.submatrix id (gridEnd w e)) j := by
  let A := (fun a => fieldStation U (terms a)) + C
  let r := gridEnd w e
  let i := (sliceIndex (m*s) d j).2.1
  let k := (sliceIndex (m*s) d j).2.2
  let M := ((word (w (j.1 0))).map A).prod
  change (out * M * input) (r i) (r k) =
    (out.submatrix r id * M * input.submatrix id r) i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

end Q484.Upper
