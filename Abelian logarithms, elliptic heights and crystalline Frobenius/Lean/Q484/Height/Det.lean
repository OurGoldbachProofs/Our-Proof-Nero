import Mathlib

namespace Q484.Height

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing K] [CommRing L] [Algebra K L]

private theorem eval_symm_det (x : Sym2 ι → L) :
    (MvPolynomial.aeval x : MvPolynomial (Sym2 ι) K →ₐ[K] L)
      (Matrix.det (Matrix.of fun i j : ι =>
        (MvPolynomial.X s(i, j) : MvPolynomial (Sym2 ι) K))) =
      Matrix.det (Matrix.of fun i j : ι => x s(i, j)) := by
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change MvPolynomial.aeval x
    (MvPolynomial.X s(i, j) : MvPolynomial (Sym2 ι) K) = x s(i, j)
  rw [MvPolynomial.aeval_X]

/-- Lines 2371–2374. The entries of the restricted symmetric form are
independent over the logarithm field. A diagonal specialization retracts
its generic determinant onto the indeterminate of a polynomial ring. -/
theorem transcendental_symm_det [Nonempty ι] {x : Sym2 ι → L}
    (hx : AlgebraicIndependent K x) :
    Transcendental K (Matrix.det (Matrix.of fun i j : ι => x s(i, j))) := by
  obtain ⟨k⟩ := (inferInstance : Nonempty ι)
  let d : ι → Polynomial K := fun i => if i = k then Polynomial.X else 1
  let y : Sym2 ι → Polynomial K := fun z =>
    if h : z.IsDiag then d (z.diagElem h) else 0
  have hy : (Matrix.of fun i j : ι => y s(i, j)) = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [y, Sym2.diagElem_mk]
    · simp [y, Sym2.mk_isDiag_iff, h]
  let D := Matrix.det (Matrix.of fun i j : ι =>
    (MvPolynomial.X s(i, j) : MvPolynomial (Sym2 ι) K))
  have hD : MvPolynomial.aeval y D = Polynomial.X := by
    unfold D
    rw [eval_symm_det, hy, Matrix.det_diagonal]
    simp [d]
  rintro ⟨p, hp, he⟩
  have hzero : Polynomial.aeval D p = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hx)
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    unfold D
    rw [eval_symm_det]
    exact he
  apply hp
  calc
    p = Polynomial.aeval (MvPolynomial.aeval y D) p := by
      rw [hD, Polynomial.aeval_X_left_apply]
    _ = 0 := by rw [Polynomial.aeval_algHom_apply, hzero, map_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Selecting a principal block retains independence of all its unordered
entries, including the diagonal. -/
theorem algebraicIndependent_symm_block {κ : Type*} {x : Sym2 ι → L}
    (hx : AlgebraicIndependent K x) (e : κ ↪ ι) :
    AlgebraicIndependent K (x ∘ Sym2.map e) :=
  hx.comp _ (Sym2.map.injective e.injective)

omit [Fintype ι] [DecidableEq ι] in
/-- For the leading block take the inclusion of the first rank-minus-one
indices. Its nonemptiness is precisely the rank-at-least-two case. -/
theorem transcendental_symm_block_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {x : Sym2 ι → L} (hx : AlgebraicIndependent K x) (e : κ ↪ ι) :
    Transcendental K (Matrix.det (Matrix.of fun i j : κ => x s(e i, e j))) := by
  have ht := transcendental_symm_det (algebraicIndependent_symm_block hx e)
  simpa only [Function.comp_apply, Sym2.map_mk] using ht

end Q484.Height
