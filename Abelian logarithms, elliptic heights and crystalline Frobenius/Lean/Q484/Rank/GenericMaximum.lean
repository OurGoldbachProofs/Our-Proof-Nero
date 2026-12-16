import Q484.Rank.Matrix

namespace Q484.Rank

open Matrix MvPolynomial

private theorem rational_nonzero {σ K : Type*} [Field K] [CharZero K]
    (p : MvPolynomial σ ℚ) (x : σ → K) (h : aeval x p ≠ 0) :
    ∃ y : σ → ℚ, aeval y p ≠ 0 := by
  by_contra! hn
  have hp : p = 0 := MvPolynomial.funext fun y => by simpa using hn y
  exact h (by rw [hp, map_zero])

private theorem square_max {σ ι K : Type*} [Field K] [CharZero K]
    [Fintype ι] (M : Matrix ι ι (MvPolynomial σ ℚ)) (x : σ → K) :
    ∃ y : σ → ℚ, (M.map (aeval x)).rank ≤ (M.map (aeval y)).rank := by
  classical
  let A := M.map (aeval x)
  obtain ⟨V, U, e, _, _, h⟩ := A.exists_rank_normal_form
  let p : Fin A.rank → ι := fun i => e.symm (Sum.inl i)
  let δ := σ ⊕ (ι × ι) ⊕ (ι × ι)
  let L : Matrix ι ι (MvPolynomial δ ℚ) :=
    Matrix.of fun i j => X (Sum.inr (Sum.inl (i,j)))
  let R : Matrix ι ι (MvPolynomial δ ℚ) :=
    Matrix.of fun i j => X (Sum.inr (Sum.inr (i,j)))
  let N := (L * M.map (rename (Sum.inl : σ → δ)) * R).submatrix p p
  have he (z : δ → K) :
      N.map (aeval z) = (L.map (aeval z) * M.map (aeval (z ∘ Sum.inl)) *
        R.map (aeval z)).submatrix p p := by
    ext i j
    simp only [N, Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      map_sum, map_mul, aeval_rename]
  have heQ (z : δ → ℚ) :
      N.map (aeval z) = (L.map (aeval z) * M.map (aeval (z ∘ Sum.inl)) *
        R.map (aeval z)).submatrix p p := by
    ext i j
    simp only [N, Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      map_sum, map_mul, aeval_rename]
  let z : δ → K := Sum.elim x (Sum.elim (Function.uncurry V) (Function.uncurry U))
  have hv : L.map (aeval z) = V := by ext i j; simp [L, z, Function.uncurry]
  have hu : R.map (aeval z) = U := by ext i j; simp [R, z, Function.uncurry]
  have hz : N.map (aeval z) = 1 := by
    rw [he, hv, hu]
    change (V * A * U).submatrix p p = 1
    rw [h]
    ext i j
    simp [p]
  have hd : aeval z N.det ≠ 0 := by
    rw [AlgHom.map_det]
    change (N.map (aeval z)).det ≠ 0
    rw [hz, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨y, hy⟩ := rational_nonzero N.det z hd
  refine ⟨y ∘ Sum.inl, ?_⟩
  rw [AlgHom.map_det] at hy
  change (N.map (aeval y)).det ≠ 0 at hy
  have hr := Matrix.rank_of_det_ne_zero hy
  rw [Fintype.card_fin] at hr
  refine hr.symm.le.trans ?_
  rw [heQ]
  exact (Matrix.rank_submatrix_le _ _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem exists_rank_aeval_eq {σ ι κ K : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype κ] (M : Matrix ι κ (MvPolynomial σ ℚ))
    {x : σ → K} (hx : AlgebraicIndependent ℚ x) :
    ∃ y : σ → ℚ, (M.map (aeval y)).rank = (M.map (aeval x)).rank := by
  classical
  let N : Matrix (ι ⊕ κ) (ι ⊕ κ) (MvPolynomial σ ℚ) := Matrix.fromBlocks 0 M 0 0
  obtain ⟨y, hy⟩ := square_max N x
  refine ⟨y, le_antisymm (rank_aeval_le M hx y) ?_⟩
  have hx' : M.map (aeval x) = (N.map (aeval x)).submatrix Sum.inl Sum.inr := by
    ext i j
    simp [N]
  rw [hx']
  refine (Matrix.rank_submatrix_le _ _ _).trans (hy.trans ?_)
  let L : Matrix (ι ⊕ κ) ι ℚ := Matrix.fromRows 1 0
  let R : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols 0 1
  have hn : N.map (aeval y) = L * M.map (aeval y) * R := by
    ext (i|i) (j|j) <;> simp [N, L, R, Matrix.mul_apply, Matrix.one_apply]
  rw [hn]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Q484.Rank

