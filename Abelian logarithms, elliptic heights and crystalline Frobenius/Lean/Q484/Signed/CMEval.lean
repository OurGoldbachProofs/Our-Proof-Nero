import Q484.Signed.CMChange
import Q484.Signed.CMTranslate

namespace Q484.Signed

open MvPolynomial Q484.Height
open scoped Matrix

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [Fintype κ] [DecidableEq κ]

/-- Evaluate the translated principal minor after congruence. The logarithm
column and the symmetric entries are assigned independently. -/
theorem cmEval_block_det_ext {L : Type*} [Field L] [Algebra K L]
    (B D : Matrix ι ι K) (h : B * D = 1) (h' : D * B = 1)
    (e : κ ↪ ι) (c : K) (q : ι → L) (H : Sym2 ι → L) :
    aeval (Sum.elim q H) (cmTranslate ι c (cmChange B D h h'
      (Matrix.det (Matrix.of fun i j : κ => X (Sum.inr s(e i,e j)))))) =
    Matrix.det (((B.map (algebraMap K L))ᵀ * (Matrix.of fun i j : ι =>
      H s(i,j) + algebraMap K L c * (q i * q j)) * B.map (algebraMap K L)).submatrix e e) := by
  rw [cmChange_block_det]
  let f := (aeval (Sum.elim q H) : MvPolynomial (ι ⊕ Sym2 ι) K →ₐ[K] L).comp
    (cmTranslate ι c).toAlgHom
  have hx (i j : ι) : f (X (Sum.inr s(i,j))) = H s(i,j) + algebraMap K L c * (q i * q j) := by
    change aeval (Sum.elim q H) (cmTranslate ι c (X (Sum.inr s(i,j)))) = _
    rw [cmTranslate_h]
    simp
  change f.toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  change f (symmCongruence B
    (fun p => (X (Sum.inr p) : MvPolynomial (ι ⊕ Sym2 ι) K)) s(e i,e j)) =
    ((B.map (algebraMap K L))ᵀ * (Matrix.of fun a b : ι =>
      H s(a,b) + algebraMap K L c * (q a * q b)) * B.map (algebraMap K L)) (e i) (e j)
  simp [symmCongruence_apply, Matrix.mul_apply, hx]

theorem cmEval_block_det (B D : Matrix ι ι K) (h : B * D = 1) (h' : D * B = 1)
    (e : κ ↪ ι) (c : K) (q : ι → K) (H : Sym2 ι → K) :
    aeval (Sum.elim q H) (cmTranslate ι c (cmChange B D h h'
      (Matrix.det (Matrix.of fun i j : κ => X (Sum.inr s(e i,e j)))))) =
    Matrix.det ((Bᵀ * (Matrix.of fun i j : ι => H s(i,j) + c * (q i * q j)) * B).submatrix e e) := by
  simpa using cmEval_block_det_ext B D h h' e c q H

end Q484.Signed
