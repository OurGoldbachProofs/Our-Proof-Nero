import Q484.General.MatrixChain

namespace Q484.General
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix
noncomputable section
variable {I Rep Core : Type} [Fintype I] [DecidableEq I]
  [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
  {H m N s copies : ℕ}

def extendLetter {X : Type} [Zero X] {n : ℕ} (f : Fin n × Bool → X)
    (i : ℕ) (b : Fin 2) : X :=
  if hi : i < n then f (⟨i,hi⟩, decide (b = 1)) else 0

set_option maxHeartbeats 2000000 in
theorem matrix_chain_family (ops : Fin (m*s) × Bool → Matrix I I ℂ)
    (out : Matrix (sliceEndpoint H m N s) I ℂ) (input : Matrix I (sliceEndpoint H m N s) ℂ)
    (U : Matrix I (Fin copies × (Rep × Core)) ℂ)
    (V : Matrix (Fin copies × (Rep × Core)) I ℂ)
    (blocks : Fin (m*s) × Bool → Fin copies → Matrix Core Core ℂ)
    (ε : Fin (m*s) × Bool → ℝ) (r : Fin (m*s) × Bool → ℕ)
    (hu : U * V = 1)
    (h : ∀ t, ∃ B E : Matrix I I ℂ, ops t = B + E ∧ (∀ x y, ‖E x y‖ ≤ ε t) ∧
      ∃ D, V * B * U = assignedBlocks (repeatedInput Rep (blocks t)) + D ∧ D.rank ≤ r t) :
    ∃ B E : Fin (m*s) × Bool → Matrix I I ℂ,
    ∃ D : Fin (m*s) × Bool → Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ,
      (∀ t, ops t = B t + E t ∧ (∀ x y, ‖E t x y‖ ≤ ε t) ∧
        V * B t * U = assignedBlocks (repeatedInput Rep (blocks t)) + D t ∧ (D t).rank ≤ r t) ∧
      (∀ i b, ((extendLetter D i b)ᵀ).rank ≤ extendLetter r i b) ∧
      ∀ j : SliceSlot H m N s,
        ((V * input)ᵀ.submatrix (chainEnd H m N s) id * gaugeProduct (fun i =>
          let b := chainLetter (sliceWord H m N s j) i
          assignedBlocks (repeatedInput Rep (fun k => (extendLetter blocks i b k)ᵀ)) +
            (extendLetter D i b)ᵀ) (m*s) * (out * U)ᵀ.submatrix id (chainEnd H m N s))
          (sliceOutput H m N s j) (sliceInput H m N s j) =
          sliceMatrix B word out input j.1 j.2 := by
  choose B E he hε hd using h
  choose D hD hr using hd
  refine ⟨B,E,D,fun t => ⟨he t,hε t,hD t,hr t⟩,?_,?_⟩
  · intro i b
    rw [Matrix.rank_transpose]
    by_cases hi : i < m*s
    · simp only [extendLetter, dif_pos hi]
      exact hr _
    · simp [extendLetter, hi]
  · refine matrix_chain B out input U V (extendLetter blocks) (extendLetter D) hu ?_
    intro i b
    simpa only [extendLetter, dif_pos i.isLt] using hD (i, decide (b = 1))

end
end Q484.General
