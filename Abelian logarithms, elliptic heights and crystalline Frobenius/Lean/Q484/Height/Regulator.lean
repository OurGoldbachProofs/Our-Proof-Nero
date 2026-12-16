import Q484.Height.Pencil
import Q484.Height.Translate

namespace Q484.Height
open MvPolynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private noncomputable def regPair (q : ι → R) (h : Sym2 ι → R) : Bool → R :=
  let B := Matrix.of fun i j => h s(i,j)
  fun t => if t then (B + Matrix.vecMulVec q q).det - B.det else B.det

private lemma regPair_eval {K : Type*} [Field K] [Algebra K R]
    (q : ι → R) (h : Sym2 ι → R) (t : Bool) :
    aeval (Sum.elim q h)
      (regPair (fun i => X (Sum.inl i) : ι → MvPolynomial (ι ⊕ Sym2 ι) K)
        (fun x => X (Sum.inr x)) t) = regPair q h t := by
  let f := (aeval (Sum.elim q h) : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] R)
  let B := Matrix.of fun i j : ι => (X (Sum.inr s(i,j)) : MvPolynomial (ι ⊕ Sym2 ι) K)
  let v := fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ Sym2 ι) K)
  have e : f B.det = (Matrix.of fun i j => h s(i,j)).det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [f, B]
  have d : f (B + Matrix.vecMulVec v v).det =
      ((Matrix.of fun i j => h s(i,j)) + Matrix.vecMulVec q q).det := by
    rw [AlgHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [f, B, v, Matrix.vecMulVec]
  cases t
  · exact e
  · exact (map_sub f _ _).trans (congrArg₂ (· - ·) d e)

/-- Section 6, lines 2415–2424. Specialization to a diagonal form. -/
theorem regulator_independent (K : Type*) [Field K] {L : Type*}
    [Field L] [Algebra K L] [Nonempty ι]
    (q : ι → L) (h : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q h)) :
    AlgebraicIndependent K (fun t : Bool => if t then
      dotProduct q ((Matrix.of fun i j => h s(i,j)).adjugate.mulVec q)
      else (Matrix.of fun i j => h s(i,j)).det) := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  let p := regPair (fun i => X (Sum.inl i) : ι → MvPolynomial (ι ⊕ Sym2 ι) K)
    (fun x => X (Sum.inr x))
  let u := h s(a,a)
  let v := q a
  let e : Bool → ι ⊕ Sym2 ι := fun t => if t then Sum.inl a else Sum.inr s(a,a)
  have he : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e]
  have huv : AlgebraicIndependent K (fun t : Bool => if t then v else u) := by
    have eq : (Sum.elim q h) ∘ e = (fun t : Bool => if t then v else u) := by
      funext t
      cases t <;> rfl
    rw [← eq]
    exact hi.comp e he
  let w := fun i => if i = a then v else 0
  let d := fun i => if i = a then u else 1
  let y : Sym2 ι → L := fun z => if hz : z.IsDiag then d (z.diagElem hz) else 0
  have hy : (Matrix.of fun i j : ι => y s(i,j)) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [y, Sym2.diagElem_mk]
    · simp [y, Sym2.mk_isDiag_iff, hij, Matrix.diagonal_apply]
  have diag : (Matrix.diagonal d).det = u ∧
      dotProduct w ((Matrix.diagonal d).adjugate.mulVec w) = v ^ 2 :=
    pencil_diag a u v
  have sp : (aeval (Sum.elim w y) : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] L) ∘ p =
      (fun t : Bool => if t then v ^ 2 else u) := by
    funext t
    simp only [Function.comp_apply, p, regPair_eval]
    simp only [regPair, hy]
    have upd := pencil_det (Matrix.diagonal d) w 1
    rw [one_smul, one_mul, diag.2] at upd
    simp [upd, diag.1]
  have hp : AlgebraicIndependent K p := by
    have hs := bool_square huv
    rw [← sp] at hs
    have eq : (aeval (Sum.elim w y)).comp (aeval p) =
        aeval ((aeval (Sum.elim w y) : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] L) ∘ p) := by
      ext1 t
      simp
    rw [algebraicIndependent_iff_injective_aeval] at hs ⊢
    intro x z hx
    apply hs
    rw [← eq]
    exact congrArg (aeval (Sum.elim w y)) hx
  have finaleq : (fun t => aeval (Sum.elim q h) (p t)) =
      (fun t : Bool => if t then
        dotProduct q ((Matrix.of fun i j => h s(i,j)).adjugate.mulVec q)
        else (Matrix.of fun i j => h s(i,j)).det) := by
    funext t
    have upd := pencil_det (Matrix.of fun i j => h s(i,j)) q 1
    rw [one_smul, one_mul] at upd
    simp only [p, regPair_eval]
    simp [regPair, upd]
  rw [← finaleq]
  have eq : (aeval (Sum.elim q h)).comp (aeval p) =
      aeval (fun t => aeval (Sum.elim q h) (p t)) := by
    ext1 t
    simp
  rw [algebraicIndependent_iff_injective_aeval, ← eq]
  exact (algebraicIndependent_iff_injective_aeval.mp hi).comp
    (algebraicIndependent_iff_injective_aeval.mp hp)

end Q484.Height
