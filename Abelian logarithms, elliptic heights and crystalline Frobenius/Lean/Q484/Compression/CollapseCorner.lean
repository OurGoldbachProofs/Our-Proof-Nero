import Q484.Compression.Substitution

namespace Q484.Compression
open Matrix MvPolynomial
noncomputable section

variable {P F U : Type*} [Fintype F] [DecidableEq U]

/-- Replace the full variables by the rows of H applied to a smaller family. -/
def cornerCollapse (A : Matrix P P ℂ) (B : Matrix P F ℂ) (H : Matrix F U ℂ) :
    Matrix (P ⊕ U) (P ⊕ U) ℂ :=
  fromBlocks A (B * H) 0 1

variable [Fintype P] [Fintype U]

theorem cornerCollapse_fixed (A : Matrix P P ℂ) (B : Matrix P F ℂ) (H : Matrix F U ℂ)
    (u : U) : linearFormSub (cornerCollapse A B H) (Sum.inr u) = X (Sum.inr u) := by
  classical
  unfold linearFormSub
  rw [Finset.sum_eq_single_of_mem (Sum.inr u) (Finset.mem_univ _)]
  · simp [cornerCollapse]
  · intro j _ hj
    cases j with
    | inl p => simp [cornerCollapse]
    | inr v =>
      have hv : u ≠ v := fun he => hj (congrArg Sum.inr he.symm)
      simp [cornerCollapse, Matrix.one_apply, hv]

variable [DecidableEq P] [DecidableEq F]

theorem cornerCollapse_intertwine (A : Matrix P P ℂ) (B : Matrix P F ℂ)
    (H : Matrix F U ℂ) :
    fromBlocks A B 0 (1 : Matrix F F ℂ) * fromBlocks (1 : Matrix P P ℂ) 0 0 H =
      fromBlocks (1 : Matrix P P ℂ) 0 0 H * cornerCollapse A B H := by
  rw [cornerCollapse, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem cornerCollapse_mul (A A' : Matrix P P ℂ) (B B' : Matrix P F ℂ)
    (H : Matrix F U ℂ)
    (h : fromBlocks A B 0 (1 : Matrix F F ℂ) *
      fromBlocks A' B' 0 (1 : Matrix F F ℂ) = 1) :
    cornerCollapse A B H * cornerCollapse A' B' H = 1 := by
  rw [fromBlocks_multiply] at h
  have ha : A * A' = 1 := by
    ext i j
    simpa [Matrix.one_apply] using congrArg
      (fun M : Matrix (P ⊕ F) (P ⊕ F) ℂ => M (Sum.inl i) (Sum.inl j)) h
  have hb : A * B' + B = 0 := by
    ext i j
    simpa [Matrix.one_apply] using congrArg
      (fun M : Matrix (P ⊕ F) (P ⊕ F) ℂ => M (Sum.inl i) (Sum.inr j)) h
  have hz : A * (B' * H) + B * H = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.add_mul, hb, Matrix.zero_mul]
  rw [cornerCollapse, cornerCollapse, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, ha, hz]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

end
end Q484.Compression
