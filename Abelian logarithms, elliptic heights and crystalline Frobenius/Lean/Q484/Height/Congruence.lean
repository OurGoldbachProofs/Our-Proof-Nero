import Mathlib
import Q484.Height.Det

namespace Q484.Height

open scoped Matrix

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing K] [CommRing L] [Algebra K L]

private def unorderedMatrix (x : Sym2 ι → L) : Matrix ι ι L :=
  Matrix.of fun i j => x s(i, j)

omit [Fintype ι] [DecidableEq ι] [CommRing L] in
private theorem unorderedMatrix_transpose (x : Sym2 ι → L) :
    (unorderedMatrix x)ᵀ = unorderedMatrix x := by
  ext i j
  exact congrArg x Sym2.eq_swap

/-- The unordered coordinates of the symmetric form after changing basis. -/
def symmCongruence (B : Matrix ι ι K) (x : Sym2 ι → L) : Sym2 ι → L :=
  let A := (algebraMap K L).mapMatrix B
  let M := Aᵀ * unorderedMatrix x * A
  Sym2.lift ⟨fun i j => M i j, by
    have h : Mᵀ = M := by
      unfold M
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        unorderedMatrix_transpose, Matrix.mul_assoc]
    intro i j
    exact congrArg (fun N : Matrix ι ι L => N j i) h⟩

theorem symmCongruence_apply (B : Matrix ι ι K) (x : Sym2 ι → L) (i j : ι) :
    symmCongruence B x s(i, j) =
      (((algebraMap K L).mapMatrix B)ᵀ *
        (Matrix.of fun a b : ι => x s(a, b)) * (algebraMap K L).mapMatrix B) i j :=
  rfl

private theorem symmCongruence_cancel (B C : Matrix ι ι K) (h : C * B = 1)
    (x : Sym2 ι → L) : symmCongruence B (symmCongruence C x) = x := by
  let A := (algebraMap K L).mapMatrix C
  let D := (algebraMap K L).mapMatrix B
  have hinv : A * D = 1 := by
    unfold A D
    rw [← map_mul, h, map_one]
  have hm : unorderedMatrix (symmCongruence C x) = Aᵀ * unorderedMatrix x * A := by
    ext i j
    rfl
  funext z
  induction z using Sym2.ind with
  | _ i j =>
    change (Dᵀ * unorderedMatrix (symmCongruence C x) * D) i j = _
    rw [hm, Matrix.mul_assoc, Matrix.mul_assoc, hinv, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.transpose_mul, hinv, Matrix.transpose_one, Matrix.one_mul]
    rfl

private theorem symmCongruence_substitution (B : Matrix ι ι K) (x : Sym2 ι → L) :
    (MvPolynomial.aeval x : MvPolynomial (Sym2 ι) K →ₐ[K] L).comp
      (MvPolynomial.aeval (symmCongruence B
        (MvPolynomial.X : Sym2 ι → MvPolynomial (Sym2 ι) K))) =
      MvPolynomial.aeval (symmCongruence B x) := by
  ext z
  induction z using Sym2.ind with
  | _ i j =>
    simp [symmCongruence_apply, Matrix.mul_apply]

/-- Lines 2368–2372. A left inverse for the basis-change matrix supplies
a left inverse on polynomial substitutions in the symmetric entries. -/
theorem algebraicIndependent_symmCongruence {x : Sym2 ι → L}
    (hx : AlgebraicIndependent K x) (B C : Matrix ι ι K) (h : C * B = 1) :
    AlgebraicIndependent K (symmCongruence B x) := by
  let X : Sym2 ι → MvPolynomial (Sym2 ι) K := MvPolynomial.X
  have hleft : Function.LeftInverse
      (MvPolynomial.aeval (symmCongruence C X) :
        MvPolynomial (Sym2 ι) K →ₐ[K] MvPolynomial (Sym2 ι) K)
      (MvPolynomial.aeval (symmCongruence B X) :
        MvPolynomial (Sym2 ι) K →ₐ[K] MvPolynomial (Sym2 ι) K) := by
    intro p
    have hcomp := symmCongruence_substitution B (symmCongruence C X)
    rw [symmCongruence_cancel B C h, MvPolynomial.aeval_X_left] at hcomp
    exact DFunLike.congr_fun hcomp p
  rw [algebraicIndependent_iff_injective_aeval, ← symmCongruence_substitution]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hleft.injective

/-- Lines 2368–2374. The restricted determinant after a change of basis. -/
theorem transcendental_symmCongruence_block_det {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {x : Sym2 ι → L}
    (hx : AlgebraicIndependent K x) (B C : Matrix ι ι K) (h : C * B = 1)
    (e : κ ↪ ι) :
    Transcendental K (Matrix.det (Matrix.of fun i j : κ =>
      (((algebraMap K L).mapMatrix B)ᵀ *
        (Matrix.of fun a b : ι => x s(a, b)) * (algebraMap K L).mapMatrix B)
          (e i) (e j))) := by
  have ht := transcendental_symm_block_det
    (algebraicIndependent_symmCongruence hx B C h) e
  simpa only [symmCongruence_apply] using ht

end Q484.Height
