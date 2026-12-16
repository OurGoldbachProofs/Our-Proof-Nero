import Q484.Signed.Direction

namespace Q484.Signed

open scoped Matrix

variable {ι α β L : Type*} [Field L]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The two determinant coordinates used in §8, lines 3731–3750. -/
noncomputable def directionDet (H : Matrix α α L) (q : α → L) (u : Bool) : L :=
  if u then (H + Matrix.vecMulVec q q).det else H.det

theorem directionDet_block (e : α ↪ ι) (x : ι ⊕ Sym2 ι → L) (u : Bool) :
    directionDet (Matrix.of fun i j => x (.inr s(e i, e j)))
      (fun i => x (.inl (e i))) u = blockReg e x u := by
  cases u <;> simp only [directionDet, blockReg, Bool.false_eq_true, ↓reduceIte,
    add_zero]
  all_goals
    apply congrArg Matrix.det
    ext i j
    simp [Matrix.vecMulVec]

private theorem direction_outer_change (M : Matrix α α L) (q : α → L) :
    Matrix.vecMulVec (Mᵀ *ᵥ q) (Mᵀ *ᵥ q) = Mᵀ * Matrix.vecMulVec q q * M := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

theorem directionDet_change (M H : Matrix α α L) (q : α → L) (u : Bool) :
    directionDet (Mᵀ * H * M) (Mᵀ *ᵥ q) u = M.det ^ 2 * directionDet H q u := by
  cases u
  · simp only [directionDet, Bool.false_eq_true, ↓reduceIte, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  · simp only [directionDet, ↓reduceIte, direction_outer_change]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring

/-- A separate change of basis is allowed in each of the two blocks. -/
theorem direction_cross_change (M H : Matrix α α L) (q : α → L)
    (N J : Matrix β β L) (p : β → L) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    (directionDet (Mᵀ * H * M) (Mᵀ *ᵥ q) false *
      directionDet (Nᵀ * J * N) (Nᵀ *ᵥ p) true =
      directionDet (Mᵀ * H * M) (Mᵀ *ᵥ q) true *
      directionDet (Nᵀ * J * N) (Nᵀ *ᵥ p) false) ↔
    (directionDet H q false * directionDet J p true =
      directionDet H q true * directionDet J p false) := by
  simp only [directionDet_change]
  rw [mul_mul_mul_comm (M.det ^ 2) _ (N.det ^ 2),
      mul_mul_mul_comm (M.det ^ 2) (directionDet H q true) (N.det ^ 2)]
  constructor
  · exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hM) (pow_ne_zero 2 hN))
  · intro e
    rw [e]

theorem block_direction_ne_after_change {K : Type*} [Field K] [Algebra K L]
    (e : α ↪ ι) (f : β ↪ ι) (b : β) (hout : ∀ i, e i ≠ f b)
    (x : ι ⊕ Sym2 ι → L) (hi : AlgebraicIndependent K x)
    (M : Matrix α α L) (N : Matrix β β L) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    let H := Matrix.of fun i j => x (.inr s(e i, e j))
    let J := Matrix.of fun i j => x (.inr s(f i, f j))
    let q := fun i => x (.inl (e i))
    let p := fun i => x (.inl (f i))
    directionDet (Mᵀ * H * M) (Mᵀ *ᵥ q) false *
      directionDet (Nᵀ * J * N) (Nᵀ *ᵥ p) true ≠
      directionDet (Mᵀ * H * M) (Mᵀ *ᵥ q) true *
      directionDet (Nᵀ * J * N) (Nᵀ *ᵥ p) false := by
  intro H J q p he
  have h := (direction_cross_change M H q N J p hM hN).mp he
  unfold H J q p at h
  simp only [directionDet_block] at h
  exact block_direction_ne e f b hout x hi h

end Q484.Signed
