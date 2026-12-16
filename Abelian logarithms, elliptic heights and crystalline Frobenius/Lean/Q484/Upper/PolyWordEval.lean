import Q484.Local.WaveShear

namespace Q484.Upper
open Q484.Local MvPolynomial

variable {V Y Ξ F K : Type} [Field F] [Field K] [Algebra F K]
    [Fintype Y] [DecidableEq Y]

theorem polyWordReindex {T R : Type} [Fintype T] [DecidableEq T] [Semiring R]
    (e : T ≃ Y) (A : Ξ → Matrix Y Y R) (L : List Ξ) :
    (L.map A).prod.submatrix e e = (L.map fun l => (A l).submatrix e e).prod := by
  induction L with
  | nil => exact Matrix.submatrix_one_equiv e
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, ← ih, Matrix.submatrix_mul_equiv]

theorem polyWordShear {R : Type} [Semiring R] (π : Equiv.Perm Y)
    (A : Ξ → Matrix Y Y R) (L : List Ξ) :
    waveShear π (L.map A).prod = (L.map fun l => waveShear π (A l)).prod :=
  polyWordReindex π A L

theorem polyWordMap {R S : Type} [Semiring R] [Semiring S] (φ : R →+* S)
    (A : Ξ → Matrix Y Y R) (L : List Ξ) :
    (L.map A).prod.map φ = (L.map fun l => (A l).map φ).prod := by
  change φ.mapMatrix (L.map A).prod = _
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
    rfl

theorem polyWordEvalMul (π : Equiv.Perm Y) (M N : Matrix Y Y (MvPolynomial V F))
    (x : V → K) :
    ((waveShear π (M * N)).map (MvPolynomial.map (algebraMap F K))).map (eval x) =
      ((waveShear π M).map (MvPolynomial.map (algebraMap F K))).map (eval x) *
      ((waveShear π N).map (MvPolynomial.map (algebraMap F K))).map (eval x) := by
  rw [← waveShear_mul]
  exact map_mul ((eval x).mapMatrix.comp
    (MvPolynomial.map (σ := V) (algebraMap F K)).mapMatrix) (waveShear π M) (waveShear π N)

theorem polyWordEvalProd (A : Ξ → Matrix Y Y (MvPolynomial V F)) (L : List Ξ)
    (x : V → K) :
    ((L.map A).prod.map (MvPolynomial.map (algebraMap F K))).map (eval x) =
      (L.map fun l => ((A l).map (MvPolynomial.map (algebraMap F K))).map (eval x)).prod := by
  rw [polyWordMap, polyWordMap]

theorem polyWordEvalReindex {T : Type} [Fintype T] [DecidableEq T]
    (e : T ≃ Y) (A : Ξ → Matrix Y Y (MvPolynomial V F)) (L : List Ξ) (x : V → K) :
    (((L.map A).prod.submatrix e e).map (MvPolynomial.map (algebraMap F K))).map (eval x) =
      (L.map fun l => (((A l).submatrix e e).map
        (MvPolynomial.map (algebraMap F K))).map (eval x)).prod := by
  rw [polyWordReindex, polyWordEvalProd]

theorem polyWordEval (π : Equiv.Perm Y) (A : Ξ → Matrix Y Y (MvPolynomial V F))
    (L : List Ξ) (x : V → K) :
    ((waveShear π (L.map A).prod).map (MvPolynomial.map (algebraMap F K))).map (eval x) =
      (L.map fun l => ((waveShear π (A l)).map (MvPolynomial.map (algebraMap F K))).map
        (eval x)).prod :=
  polyWordEvalReindex π A L x

theorem polyWordEvalC (M : Matrix Y Y F) (x : V → K) :
    ((M.map (C : F →+* MvPolynomial V F)).map (MvPolynomial.map (algebraMap F K))).map
      (eval x) = M.map (algebraMap F K) := by
  ext i j
  simp only [Matrix.map_apply, MvPolynomial.map_C, MvPolynomial.eval_C]

theorem polyWordEvalShearC (π : Equiv.Perm Y) (M : Matrix Y Y F) (x : V → K) :
    ((waveShear π (M.map (C : F →+* MvPolynomial V F))).map
      (MvPolynomial.map (algebraMap F K))).map (eval x) =
      waveShear π (M.map (algebraMap F K)) :=
  polyWordEvalC (waveShear π M) x

theorem polyWordEvalConst (π : Equiv.Perm Y) (A : Ξ → Matrix Y Y F)
    (L : List Ξ) (x : V → K) :
    ((waveShear π (L.map fun l => (A l).map (C : F →+* MvPolynomial V F)).prod).map
      (MvPolynomial.map (algebraMap F K))).map (eval x) =
      waveShear π ((L.map A).prod.map (algebraMap F K)) := by
  rw [← polyWordMap]
  exact polyWordEvalShearC π _ x

end Q484.Upper
