import Mathlib

namespace Q484.Compression

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ)

def splitCornerEquiv : (↥(fullᶜ) ⊕ ↥full) ≃ σ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i ∈ full then Sum.inr ⟨i,h⟩ else Sum.inl ⟨i,Finset.mem_compl.mpr h⟩
  left_inv := by
    rintro (i | i)
    · simp [Finset.mem_compl.mp i.property]
    · simp [i.property]
  right_inv i := by by_cases hi : i ∈ full <;> simp [hi]

theorem splitCorner_blocks (A : Matrix σ σ ℂ)
    (h : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0) :
    A.submatrix (splitCornerEquiv full) (splitCornerEquiv full) =
      Matrix.fromBlocks
        (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val))
        (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥full => i.val)) 0 1 := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have hn : i.val ≠ j.val := fun e =>
      (Finset.mem_compl.mp j.property) (e ▸ i.property)
    change A i.val j.val = 0
    simp [h _ i.property, hn]
  · change A i.val j.val = (1 : Matrix (↥full) (↥full) ℂ) i j
    simp only [h _ i.property, Matrix.one_apply, Subtype.val_inj]

theorem splitCorner_reindex_mul (A B : Matrix σ σ ℂ) (hAB : A * B = 1) :
    A.submatrix (splitCornerEquiv full) (splitCornerEquiv full) *
    B.submatrix (splitCornerEquiv full) (splitCornerEquiv full) = 1 := by
  let e := splitCornerEquiv full
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = (A * B) (e i) (e j) := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp only [hAB, Matrix.one_apply, e.injective.eq_iff]

theorem splitCorner_inverse_rows (A B : Matrix σ σ ℂ)
    (hA : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0) (hAB : A * B = 1) :
    ∀ i ∈ full, ∀ j, B i j = if i = j then 1 else 0 := by
  intro i hi j
  have h := congrArg (fun M : Matrix σ σ ℂ => M i j) hAB
  simpa [Matrix.mul_apply, hA i hi, ite_mul, Matrix.one_apply] using h

theorem splitCorner_blocks_mul (A B : Matrix σ σ ℂ)
    (hA : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0)
    (hB : ∀ i ∈ full, ∀ j, B i j = if i = j then 1 else 0) (hAB : A * B = 1) :
    Matrix.fromBlocks
      (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val))
      (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥full => i.val)) 0 (1 : Matrix ↥full ↥full ℂ) *
    Matrix.fromBlocks
      (B.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val))
      (B.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥full => i.val)) 0 (1 : Matrix ↥full ↥full ℂ) = 1 := by
  rw [← splitCorner_blocks full A hA, ← splitCorner_blocks full B hB]
  exact splitCorner_reindex_mul full A B hAB

theorem splitCorner_mul (A B : Matrix σ σ ℂ)
    (hB : ∀ i ∈ full, ∀ j, B i j = if i = j then 1 else 0) (hAB : A * B = 1) :
    A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val) *
    B.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val) = 1 := by
  have h := splitCorner_reindex_mul full A B hAB
  rw [splitCorner_blocks full B hB] at h
  ext i j
  have hij := congrArg (fun M : Matrix (↥(fullᶜ) ⊕ ↥full) (↥(fullᶜ) ⊕ ↥full) ℂ =>
    M (Sum.inl i) (Sum.inl j)) h
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
    splitCornerEquiv] using hij

end Q484.Compression
