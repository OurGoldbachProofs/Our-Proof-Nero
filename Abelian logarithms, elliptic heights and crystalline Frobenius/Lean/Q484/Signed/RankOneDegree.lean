import Q484.Height.Pencil

namespace Q484.Signed
open Polynomial

/- §8, lines 3915–3924. Along each symmetric rank-one line, the
determinant is affine even when the base point is singular. -/
theorem rankOneDegree {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (v : ι → R) :
    (Matrix.det (Matrix.of fun i j : ι =>
      Polynomial.C (A i j) + Polynomial.X * Polynomial.C (v i * v j))).natDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · have hz (q : Polynomial R) : q.natDegree ≤ 1 := by
      rw [show q = 0 from Subsingleton.elim _ _, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    exact hz _
  let w := fun i => C (v i)
  have h : (Matrix.of fun i j => C (A i j) + X * C (v i * v j)) =
      A.map C + (X : Polynomial R) • Matrix.vecMulVec w w := by
    ext i j
    simp [Matrix.vecMulVec, w]
  have h1 : A.map C + Matrix.vecMulVec w w = (A + Matrix.vecMulVec v v).map C := by
    ext i j
    simp [Matrix.vecMulVec, w]
  have e := Q484.Height.pencil_det (A.map C) w 1
  have hdet (M : Matrix ι ι R) : (M.map C).det = C M.det :=
    (RingHom.map_det C M).symm
  rw [one_smul, one_mul, h1, hdet, hdet] at e
  have he : dotProduct w ((A.map C).adjugate.mulVec w) =
      C (A + Matrix.vecMulVec v v).det - C A.det := by
    rw [e, add_sub_cancel_left]
  rw [h, Q484.Height.pencil_det, hdet, he, ← map_sub]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · apply le_trans Polynomial.natDegree_mul_le
    simp

end Q484.Signed
