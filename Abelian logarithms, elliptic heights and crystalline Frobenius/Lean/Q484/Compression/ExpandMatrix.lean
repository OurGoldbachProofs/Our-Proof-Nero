import Q484.Compression.CollapsedRank

namespace Q484.Compression
open Matrix

variable {σ U : Type*} [Fintype σ] [DecidableEq σ]
  (full : Finset σ) (H : Matrix ↥full U ℂ)

noncomputable def expandMatrix : Matrix σ (↥(fullᶜ) ⊕ U) ℂ :=
  (fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H).submatrix
    (splitCornerEquiv full).symm id

theorem expandMatrix_apply (x : ↥(fullᶜ) ⊕ ↥full) (j : ↥(fullᶜ) ⊕ U) :
    expandMatrix full H (splitCornerEquiv full x) j =
      fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H x j := by
  simp only [expandMatrix, submatrix_apply, Equiv.symm_apply_apply, id_eq]

variable [Fintype U] [DecidableEq U]

theorem expandMatrix_intertwine (A : Matrix σ σ ℂ)
    (hA : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0) :
    A * expandMatrix full H = expandMatrix full H * collapsedSub full H A := by
  let e := splitCornerEquiv full
  let D := fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H
  have h : A.submatrix e e * D = D * collapsedSub full H A := by
    unfold e
    rw [splitCorner_blocks full A hA]
    exact cornerCollapse_intertwine _ _ H
  ext i j
  obtain ⟨x,rfl⟩ := e.surjective i
  calc
    _ = (A.submatrix e e * D) x j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      symm
      apply Fintype.sum_equiv e
      intro k
      change A (e x) (e k) * D k j = A (e x) (e k) * expandMatrix full H (splitCornerEquiv full k) j
      rw [expandMatrix_apply]
    _ = (D * collapsedSub full H A) x j := by rw [h]
    _ = _ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      unfold e
      rw [expandMatrix_apply]

end Q484.Compression
