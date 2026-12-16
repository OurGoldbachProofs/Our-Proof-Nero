import Q484.Spectral.Packing

namespace Q484.Spectral

open Matrix

/-! Lines 4870–4878. Different times have different embeddings. -/

variable {ι κ μ ν : Type*} {K : Type*} [Field K]

def paddingMatrix (K : Type*) [Field K] [DecidableEq μ] (e : ι ↪ μ) :
    Matrix μ ι K := Matrix.of fun x i => if e i = x then 1 else 0

variable [DecidableEq μ] [DecidableEq ν] [Fintype ι] [Fintype κ]

def padMatrix (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K) : Matrix μ ν K :=
  paddingMatrix K e * M * (paddingMatrix K f)ᵀ

theorem padMatrix_apply (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K) (i : ι) (j : κ) :
    padMatrix e f M (e i) (f j) = M i j := by
  unfold padMatrix
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.transpose_apply, show paddingMatrix K f (f j) j = 1 by simp [paddingMatrix],
      mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [paddingMatrix]
    · intro k _ hk
      simp [paddingMatrix, show e k ≠ e i from fun h => hk (e.injective h)]
    · simp
  · intro k _ hk
    simp [paddingMatrix, show f k ≠ f j from fun h => hk (f.injective h)]
  · simp

theorem padMatrix_zero_row (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K)
    (x : μ) (y : ν) (hx : x ∉ Set.range e) : padMatrix e f M x y = 0 := by
  have h : ∀ i, e i ≠ x := fun i hi => hx ⟨i, hi⟩
  simp [padMatrix, paddingMatrix, Matrix.mul_apply, h]

theorem padMatrix_zero_col (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K)
    (x : μ) (y : ν) (hy : y ∉ Set.range f) : padMatrix e f M x y = 0 := by
  have h : ∀ j, f j ≠ y := fun j hj => hy ⟨j, hj⟩
  simp [padMatrix, paddingMatrix, Matrix.mul_apply, h]

variable [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem padding_retract (K : Type*) [Field K] [DecidableEq ι] (e : ι ↪ μ) :
    (paddingMatrix K e)ᵀ * paddingMatrix K e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [paddingMatrix, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  · intro x _ hx
    simp [paddingMatrix, Ne.symm hx]
  · simp

theorem unpad_padMatrix (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K) :
    (paddingMatrix K e)ᵀ * padMatrix e f M * paddingMatrix K f = M := by
  classical
  unfold padMatrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, padding_retract, Matrix.one_mul,
    Matrix.mul_assoc, padding_retract, Matrix.mul_one]

theorem rank_padMatrix (e : ι ↪ μ) (f : κ ↪ ν) (M : Matrix ι κ K) :
    (padMatrix e f M).rank = M.rank := by
  classical
  apply le_antisymm
  · unfold padMatrix
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · exact (congrArg Matrix.rank (unpad_padMatrix e f M)).symm.le.trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

omit [Fintype μ] in
/-- Adjacent maps use the same encoding at their shared time. -/
theorem padMatrix_mul {δ η : Type*} [Fintype δ] [DecidableEq η]
    (e : ι ↪ μ) (f : κ ↪ ν) (g : δ ↪ η) (M : Matrix ι κ K) (N : Matrix κ δ K) :
    padMatrix e f M * padMatrix f g N = padMatrix e g (M * N) := by
  classical
  unfold padMatrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (paddingMatrix K f)ᵀ,
    padding_retract, Matrix.mul_one, Matrix.mul_assoc (paddingMatrix K e) M N]

/-- Keep all auxiliary indices, including the repeated block index, unchanged. -/
def packingWithCopies (ι : Type*) (A r s j : ℕ) (hr : 0 < r) (hj : j ≤ s) :
    (Fin A × ι) ↪ ((Fin r × Fin (packingBound A r s)) × ι) where
  toFun x := (packingEmbedding A r s j hr hj x.1, x.2)
  inj' := by
    intro x y h
    have h' := Prod.mk.inj h
    exact Prod.ext ((packingEmbedding A r s j hr hj).injective h'.1) h'.2

theorem packedCorrection_rank [DecidableEq ι] [DecidableEq κ]
    {A r s j k : ℕ} (hr : 0 < r) (hj : j ≤ s) (hk : k ≤ s)
    (M : Matrix (Fin A × ι) (Fin A × κ) K) :
    (padMatrix (packingWithCopies ι A r s j hr hj)
      (packingWithCopies κ A r s k hr hk) M).rank = M.rank :=
  rank_padMatrix _ _ _

end Q484.Spectral
