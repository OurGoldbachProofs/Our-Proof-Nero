import Mathlib

namespace Q484.Curve
open MvPolynomial

variable {k K σ I J : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype I] [Fintype J]

private theorem compression_map_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {a b c : Type*} [Fintype b] (P : Matrix a b A) (Q : Matrix b c A) :
    (P * Q).map f = P.map f * Q.map f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem map_compression {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {r : ℕ} (L : Matrix (Fin r) I A) (M : Matrix I J A)
    (R : Matrix J (Fin r) A) :
    f (L * M * R).det = (L.map f * M.map f * R.map f).det := by
  rw [RingHom.map_det]
  change ((L * M * R).map f).det = _
  rw [compression_map_mul, compression_map_mul]

private noncomputable def compressionPolynomial (M : Matrix I J (MvPolynomial σ k)) (r : ℕ) :
    MvPolynomial (σ ⊕ ((Fin r × I) ⊕ (J × Fin r))) k :=
  ((Matrix.of fun (a : Fin r) (i : I) => X (R := k) (σ := σ ⊕ ((Fin r × I) ⊕ (J × Fin r))) (Sum.inr (Sum.inl (a,i)))) *
    M.map (rename (Sum.inl : σ → σ ⊕ ((Fin r × I) ⊕ (J × Fin r)))) *
    (Matrix.of fun (j : J) (b : Fin r) => X (R := k) (σ := σ ⊕ ((Fin r × I) ⊕ (J × Fin r))) (Sum.inr (Sum.inr (j,b))))).det

private theorem eval_compression (M : Matrix I J (MvPolynomial σ k)) (r : ℕ)
    (x : σ → K) (L : Matrix (Fin r) I K) (R : Matrix J (Fin r) K) :
    aeval (Sum.elim x (Sum.elim (Function.uncurry L) (Function.uncurry R)))
      (compressionPolynomial M r) = (L * M.map (aeval x) * R).det := by
  let f := aeval (R := k) (Sum.elim x (Sum.elim (Function.uncurry L) (Function.uncurry R)))
  have h : f.comp (rename Sum.inl) = aeval x := by
    ext i
    simp [f]
  unfold compressionPolynomial
  refine (map_compression (I := I) (J := J) (r := r) f.toRingHom _ _ _).trans ?_
  have hm : (M.map (rename Sum.inl)).map f.toRingHom = M.map (aeval x) := by
    ext i j
    exact DFunLike.congr_fun h (M i j)
  rw [hm]
  have hl : (Matrix.of fun (a : Fin r) (i : I) =>
      X (R := k) (σ := σ ⊕ ((Fin r × I) ⊕ (J × Fin r))) (Sum.inr (Sum.inl (a,i)))).map f.toRingHom = L := by
    ext a i
    simp [f, Function.uncurry]
  have hr : (Matrix.of fun (j : J) (b : Fin r) =>
      X (R := k) (σ := σ ⊕ ((Fin r × I) ⊕ (J × Fin r))) (Sum.inr (Sum.inr (j,b)))).map f.toRingHom = R := by
    ext j b
    simp [f, Function.uncurry]
  rw [hl, hr]

private theorem eval_constants {a b : Type*} (N : Matrix a b k) (z : σ → K) :
    (N.map (C (σ := σ))).map (aeval z).toRingHom = N.map (algebraMap k K) := by
  ext i j
  simp

private theorem transfer_constants (M : Matrix I J (MvPolynomial σ k)) {r : ℕ}
    (L : Matrix (Fin r) I k) (R : Matrix J (Fin r) k) (z : σ → K) :
    aeval z (L.map (C (σ := σ)) * M * R.map (C (σ := σ))).det =
      (L.map (algebraMap k K) * M.map (aeval z) * R.map (algebraMap k K)).det := by
  refine (map_compression (I := I) (J := J) (r := r) (aeval (R := k) z).toRingHom _ _ _).trans ?_
  rw [eval_constants, eval_constants]
  rfl

/-- A universal compression identity over the coefficient field holds
at every point over every extension field, including nongeneric points. -/
theorem compression_specialize [Infinite k] (M : Matrix I J (MvPolynomial σ k))
    (x : σ → K) (r : ℕ)
    (ht : ∀ (y : σ → k) (L : Matrix (Fin r) I k) (R : Matrix J (Fin r) k),
      (L * M.map (aeval y) * R).det = 0) :
    ∀ (L : Matrix (Fin r) I K) (R : Matrix J (Fin r) K),
      (L * M.map (aeval x) * R).det = 0 := by
  intro L R
  have hp : compressionPolynomial M r = 0 := by
    apply MvPolynomial.funext
    intro z
    let y := fun i => z (Sum.inl i)
    let U : Matrix (Fin r) I k := Matrix.of fun a i => z (Sum.inr (Sum.inl (a,i)))
    let V : Matrix J (Fin r) k := Matrix.of fun j b => z (Sum.inr (Sum.inr (j,b)))
    have he : Sum.elim y (Sum.elim (Function.uncurry U) (Function.uncurry V)) = z := by
      funext a
      rcases a with a | (⟨a,i⟩ | ⟨j,b⟩) <;> rfl
    have hz := (eval_compression M r y U V).trans (ht y U V)
    rw [he] at hz
    simpa using hz
  rw [← eval_compression, hp, map_zero]

theorem compression_generic_iff [Infinite k] (M : Matrix I J (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x) (r : ℕ) :
    (∀ (L : Matrix (Fin r) I K) (R : Matrix J (Fin r) K),
      (L * M.map (aeval x) * R).det = 0) ↔
    ∀ (y : σ → k) (L : Matrix (Fin r) I k) (R : Matrix J (Fin r) k),
      (L * M.map (aeval y) * R).det = 0 := by
  constructor
  · intro ht y L R
    let P := (L.map (C (σ := σ)) * M * R.map (C (σ := σ))).det
    have hp : P = 0 := hx (by unfold P; rw [transfer_constants M L R x, ht, map_zero])
    have hy := transfer_constants M L R y
    unfold P at hp
    rw [hp, map_zero] at hy
    simpa using hy.symm
  · exact compression_specialize M x r

end Q484.Curve




