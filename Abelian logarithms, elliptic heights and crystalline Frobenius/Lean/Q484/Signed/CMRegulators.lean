import Q484.Height.Pencil

namespace Q484.Signed
open MvPolynomial Q484.Height
noncomputable section

variable {I F L : Type*} {ι : I → Type*} [Field F] [Field L] [Algebra F L]
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]

private def cmRegPoly (F : Type*) [Field F] (ι : I → Type*)
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (t : I × Bool) :
    MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F :=
  let B : Matrix (ι t.1) (ι t.1) (MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F) :=
    Matrix.of fun i j => X ⟨t.1, Sum.inr s(i,j)⟩
  let v : ι t.1 → MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F :=
    fun i => X ⟨t.1, Sum.inl i⟩
  if t.2 then (B + Matrix.vecMulVec v v).det - B.det else B.det

omit [∀ i, Nonempty (ι i)] in
private theorem cmRegEval {R : Type*} [CommRing R] [Algebra F R]
    (q : ∀ i, ι i → R) (H : ∀ i, Sym2 (ι i) → R) (t : I × Bool) :
    aeval (fun z : Σ i, ι i ⊕ Sym2 (ι i) => Sum.elim (q z.1) (H z.1) z.2)
      (cmRegPoly F ι t) =
      if t.2 then dotProduct (q t.1)
        ((Matrix.of fun i j => H t.1 s(i,j)).adjugate.mulVec (q t.1))
      else (Matrix.of fun i j => H t.1 s(i,j)).det := by
  let f : MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F →ₐ[F] R :=
    aeval (fun z => Sum.elim (q z.1) (H z.1) z.2)
  let B : Matrix (ι t.1) (ι t.1) (MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F) :=
    Matrix.of fun i j => X ⟨t.1, Sum.inr s(i,j)⟩
  let v : ι t.1 → MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F :=
    fun i => X ⟨t.1, Sum.inl i⟩
  let M := Matrix.of fun i j => H t.1 s(i,j)
  have he : f B.det = M.det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [f, B, M]
  have hd : f (B + Matrix.vecMulVec v v).det =
      (M + Matrix.vecMulVec (q t.1) (q t.1)).det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [f, B, M, v, Matrix.vecMulVec]
  have hu := pencil_det M (q t.1) 1
  rw [one_smul, one_mul] at hu
  change f (if t.2 then (B + Matrix.vecMulVec v v).det - B.det else B.det) = _
  split
  · rw [map_sub, hd, he, hu, add_sub_cancel_left]
  · exact he

set_option maxHeartbeats 600000 in
/-- Lines 3893–3905. Specialize each diagonal entry at the distinguished
index to a square so both output coordinates are squares of distinct variables. -/
theorem cmRegulators (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2)) :
    AlgebraicIndependent F (fun t : I × Bool => if t.2 then dotProduct (q t.1)
      ((Matrix.of fun i j => H t.1 s(i,j)).adjugate.mulVec (q t.1))
      else (Matrix.of fun i j => H t.1 s(i,j)).det) := by
  classical
  let a (i : I) : ι i := Classical.choice inferInstance
  let u (i : I) : MvPolynomial (I × Bool) F := X (i, false) ^ 2
  let v (i : I) : MvPolynomial (I × Bool) F := X (i, true)
  let w (i : I) (j : ι i) := if j = a i then v i else 0
  let d (i : I) (j : ι i) := if j = a i then u i else 1
  let y (i : I) (z : Sym2 (ι i)) := if hz : z.IsDiag then d i (z.diagElem hz) else 0
  let f : MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F →ₐ[F] MvPolynomial (I × Bool) F :=
    aeval (fun z => Sum.elim (w z.1) (y z.1) z.2)
  have he : f.comp (aeval (cmRegPoly F ι)) =
      MvPolynomial.expand (σ := I × Bool) (R := F) 2 := by
    ext1 t
    obtain ⟨i, b⟩ := t
    have hy : (Matrix.of fun j k => y i s(j,k)) = Matrix.diagonal (d i) := by
      ext j k : 1
      by_cases h : j = k
      · subst k
        simp [y, Sym2.diagElem_mk]
      · simp [y, Sym2.mk_isDiag_iff, h]
    have diag : (Matrix.diagonal (d i)).det = u i ∧
        dotProduct (w i) ((Matrix.diagonal (d i)).adjugate.mulVec (w i)) = v i ^ 2 :=
      pencil_diag (a i) (u i) (v i)
    rw [AlgHom.comp_apply, aeval_X]
    unfold f
    rw [cmRegEval]
    simp only [hy, diag.1, diag.2]
    cases b <;> simp [u, v]
  have hp : AlgebraicIndependent F (cmRegPoly F ι) := by
    intro p r h
    apply MvPolynomial.expand_injective (n := 2) (by decide)
    rw [← he]
    exact congrArg f h
  let g : MvPolynomial (Σ i, ι i ⊕ Sym2 (ι i)) F →ₐ[F] L :=
    aeval (fun z => Sum.elim (q z.1) (H z.1) z.2)
  have hg : AlgebraicIndependent F (g ∘ cmRegPoly F ι) :=
    hp.map' (f := g) (algebraicIndependent_iff_injective_aeval.mp hx)
  convert hg using 1
  funext t
  exact (cmRegEval (F := F) q H t).symm

end
end Q484.Signed
