import Q484.Criterion.LocalMaskTransport
import Q484.Criterion.SlicePosition
import Q484.Smooth.SliceWord

namespace Q484.General
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix
noncomputable section
variable {I X J Rep Core : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
  {H m N s copies : ℕ}

private theorem transfer (U : Matrix I X ℂ) (V : Matrix X I ℂ) (hu : U * V = 1)
    (A : ℕ → Matrix I I ℂ) (B : ℕ → Matrix X X ℂ)
    (n : ℕ) (hb : ∀ i < n, V * A i * U = (B i)ᵀ) :
    U * (gaugeProduct B n)ᵀ * V = ((List.range n).map A).prod := by
  induction n with
  | zero => simp [gaugeProduct, hu]
  | succ n ih =>
    rw [gaugeProduct, transpose_mul, ← hb n (Nat.lt_succ_self n), List.range_succ,
      List.map_append, List.prod_append, ← ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      Matrix.mul_assoc, hu]

def chainEnd (H m N s : ℕ) (x : EndIndex (m*s) (Fintype.card (sliceData H m N s))) :
    sliceEndpoint H m N s := ((Fintype.equivFin _).symm x.2, sliceBits m s x.1)

private theorem transpose_blocks (c : Fin copies → Matrix Core Core ℂ) :
    (assignedBlocks (repeatedInput Rep c))ᵀ =
      assignedBlocks (repeatedInput Rep (fun i => (c i)ᵀ)) := by
  ext i j : 1
  by_cases h : i.1 = j.1
  · by_cases h' : i.2.1 = j.2.1
    · simp [assignedBlocks, repeatedInput, Matrix.kronecker_apply, Matrix.one_apply, h, h']
    · simp [assignedBlocks, repeatedInput, Matrix.kronecker_apply, Matrix.one_apply,
        h, h', Ne.symm h']
  · simp [assignedBlocks, h, Ne.symm h]

set_option maxHeartbeats 2000000 in
theorem matrix_chain (ops : Fin (m*s) × Bool → Matrix I I ℂ)
    (out : Matrix (sliceEndpoint H m N s) I ℂ) (input : Matrix I (sliceEndpoint H m N s) ℂ)
    (U : Matrix I (Fin copies × (Rep × Core)) ℂ)
    (V : Matrix (Fin copies × (Rep × Core)) I ℂ)
    (blocks : ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
    (change : ℕ → Fin 2 → Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ)
    (hu : U * V = 1)
    (hletter : ∀ (i : Fin (m*s)) (b : Fin 2), V * ops (i, decide (b = 1)) * U =
      assignedBlocks (repeatedInput Rep (blocks i.val b)) + change i.val b)
    (j : SliceSlot H m N s) :
    ((V * input)ᵀ.submatrix (chainEnd H m N s) id * gaugeProduct (fun i =>
      let b := chainLetter (sliceWord H m N s j) i
      assignedBlocks (repeatedInput Rep (fun k => (blocks i b k)ᵀ)) +
        (change i b)ᵀ) (m*s) * (out * U)ᵀ.submatrix id (chainEnd H m N s))
      (sliceOutput H m N s j) (sliceInput H m N s j) =
      sliceMatrix ops word out input j.1 j.2 := by
  let A := fun i : ℕ => if hi : i < m*s then ops (⟨i,hi⟩, j.1.1 ⟨i,hi⟩) else 0
  let B := fun i : ℕ =>
    let b := chainLetter (sliceWord H m N s j) i
    assignedBlocks (repeatedInput Rep (fun k => (blocks i b k)ᵀ)) + (change i b)ᵀ
  have hb (i : ℕ) (hi : i < m*s) : V * A i * U = (B i)ᵀ := by
    let l : Fin (m*s) := ⟨i,hi⟩
    have he : decide (sliceWord H m N s j l = 1) = j.1.1 l := by
      change sliceBits m s ((sliceBits m s).symm j.1.1) l = _
      rw [Equiv.apply_symm_apply]
    have he' := hletter l (sliceWord H m N s j l)
    rw [he] at he'
    simp only [A, dif_pos hi, B, chainLetter, transpose_add, transpose_blocks,
      transpose_transpose]
    exact he'
  have hw : (List.range (m*s)).map A = (word j.1.1).map ops := by
    apply List.ext_getElem
    · simp
    intro n hn hn'
    have h : n < m*s := by simpa using hn
    simp [word, A, h]
  have ht := transfer U V hu A B (m*s) hb
  rw [hw] at ht
  have he : (V * input)ᵀ * gaugeProduct B (m*s) * (out * U)ᵀ =
      (out * (((word j.1.1).map ops).prod * input))ᵀ := by
    rw [← ht]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hsub (L : Matrix (sliceEndpoint H m N s) (Fin copies × (Rep × Core)) ℂ)
      (R : Matrix (Fin copies × (Rep × Core)) (sliceEndpoint H m N s) ℂ) :
      L.submatrix (chainEnd H m N s) id * gaugeProduct B (m*s) *
        R.submatrix id (chainEnd H m N s) =
        (L * gaugeProduct B (m*s) * R).submatrix (chainEnd H m N s) (chainEnd H m N s) := by
    ext a b : 1
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  change ((V * input)ᵀ.submatrix (chainEnd H m N s) id * gaugeProduct B (m*s) *
    (out * U)ᵀ.submatrix id (chainEnd H m N s)) (sliceOutput H m N s j)
      (sliceInput H m N s j) = _
  rw [hsub, he]
  rw [Matrix.submatrix_apply, Matrix.transpose_apply]
  simp [chainEnd, sliceOutput, sliceInput, sliceMatrix]

end
end Q484.General
