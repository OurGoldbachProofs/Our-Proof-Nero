import Mathlib

namespace Q484.JointCrystal
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
noncomputable section
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K]

theorem curveBoxFractionEval {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra K R] [Algebra R L] [Algebra K L] [IsScalarTower K R L] [IsFractionRing R L]
    (φ : R →ₐ[K] K) (f : L) (a b A B : R) (d : K)
    (he : f * algebraMap R L A = algebraMap K L d * algebraMap R L B)
    (hf : f * algebraMap R L b = algebraMap R L a) (hb : φ b ≠ 0) :
    φ a / φ b * φ A = d * φ B := by
  have h : a * A = algebraMap K R d * B * b := by
    apply IsFractionRing.injective R L
    rw [map_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply K R L, ← hf]
    linear_combination algebraMap R L b * he
  have h' := congrArg φ h
  simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h'
  rw [div_mul_eq_mul_div, div_eq_iff hb]
  exact h'

variable {W : WeierstrassCurve.Affine K} {u v : K}

def curveBoxPointEval (h : W.Equation u v) : W.CoordinateRing →ₐ[K] K := by
  have he : W.polynomial.eval₂ (aeval (R := K) u) v = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C]
    change v^2 + aeval u (C W.a₁ * X + C W.a₃) * v -
      aeval u (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) = 0
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, add_mul, ← add_assoc,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact (W.equation_iff' _ _).mp h
  exact AdjoinRoot.liftAlgHom W.polynomial (aeval u) v he

theorem curveBoxPointEval_X (h : W.Equation u v) (x : K) :
    curveBoxPointEval h (XClass W x) = u - x := by
  change curveBoxPointEval h (AdjoinRoot.of W.polynomial (X - C x)) = _
  unfold curveBoxPointEval
  rw [AdjoinRoot.liftAlgHom_of]
  simp

theorem curveBoxPointEval_Y (h : W.Equation u v) (x y m : K) :
    curveBoxPointEval h (YClass W (linePolynomial x y m)) = v - (m * (u - x) + y) := by
  rw [YClass, map_sub]
  change curveBoxPointEval h (AdjoinRoot.root W.polynomial -
    AdjoinRoot.of W.polynomial (linePolynomial x y m)) = _
  unfold curveBoxPointEval
  rw [map_sub, AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_of]
  simp [linePolynomial] <;> ring

theorem curveBoxFractionLine (h : W.Equation u v) (f : W.FunctionField)
    (a b : W.CoordinateRing) (x y m z d : K)
    (he : f * algebraMap W.CoordinateRing W.FunctionField (YClass W (linePolynomial x y m)) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField (XClass W z))
    (hf : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a) (hb : curveBoxPointEval h b ≠ 0) :
    curveBoxPointEval h a / curveBoxPointEval h b * (v - (m * (u - x) + y)) =
      d * (u - z) := by
  simpa only [curveBoxPointEval_X,curveBoxPointEval_Y] using
    curveBoxFractionEval (curveBoxPointEval h) f a b _ _ d he hf hb

theorem curveBoxFractionNeg (h : W.Equation u (-v)) (f : W.FunctionField)
    (a b : W.CoordinateRing) (x y m z d : K)
    (he : f * algebraMap W.CoordinateRing W.FunctionField (YClass W (linePolynomial x y m)) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField (XClass W z))
    (hf : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a) (hb : curveBoxPointEval h b ≠ 0)
    (hn : v + (m * (u - x) + y) ≠ 0) :
    curveBoxPointEval h a / curveBoxPointEval h b = -(d * (u - z)) / (v + (m * (u - x) + y)) := by
  apply (eq_div_iff hn).mpr
  linear_combination -(curveBoxFractionLine h f a b x y m z d he hf hb)

end
end Q484.JointCrystal
