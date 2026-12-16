import Q473Plus.Effect.RankDegree

namespace Q473Plus.Effect.CornerTransport

open Matrix

variable {R : Type*} [Ring R] {r : ℕ} {e f : R}

theorem trace_intertwiner (A B X : Matrix (Fin r) (Fin r) ℤ)
    (h : X * A = B * X) (hd : X.det ≠ 0) : A.trace = B.trace := by
  apply mul_left_cancel₀ hd
  calc
    _ = (X.adjugate * (X * A)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    _ = ((B * X) * X.adjugate).trace := by rw [h, Matrix.trace_mul_comm]
    _ = _ := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, mul_smul_comm, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]

theorem ideal_trace_eq (E : Coordinates e r) (F : Coordinates f r)
    (x y : R) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (b : R) : (E.action b).trace = (F.action b).trace := by
  apply trace_intertwiner _ _ _ (matrix_right E F x b)
  intro h
  have hd := congrArg Matrix.det (matrix_product E F x y a hx hyx)
  rw [Matrix.det_mul, h, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul,
    Matrix.det_one, mul_one] at hd
  exact (ne_of_gt (by positivity)) hd.symm

theorem ideal_gram_eq (E : Coordinates e r) (F : Coordinates f r)
    (x y : R) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (b c : R) :
    (E.action b * E.action c).trace = (F.action b * F.action c).trace := by
  have prod {d : R} (D : Coordinates d r) : D.action b * D.action c = D.action (c * b) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec]
    apply (Function.LeftInverse.injective (show Function.LeftInverse D.encode D.decode
      from D.roundtrip))
    rw [D.right, D.right, D.right, mul_assoc]
  rw [prod E, prod F]
  exact ideal_trace_eq E F x y a ha hx hyx _

end Q473Plus.Effect.CornerTransport
