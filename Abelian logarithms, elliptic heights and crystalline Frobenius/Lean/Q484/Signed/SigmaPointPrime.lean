import Q484.Signed.SigmaFibres

namespace Q484.Signed

open scoped nonZeroDivisors
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

theorem sigma_point_ideal_maximal {P : W.Point} (hP : P ≠ 0) :
    (sigmaPointIdeal P).IsMaximal := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    apply Ideal.Quotient.maximal_of_isField
    exact (quotientXYIdealEquiv (W' := W) (x := x) (y := Polynomial.C y)
      h.1).toRingEquiv.toMulEquiv.isField (Field.toIsField F)

theorem sigma_point_ideal_prime {P : W.Point} (hP : P ≠ 0) :
    (sigmaPointIdeal P).IsPrime :=
  (sigma_point_ideal_maximal hP).isPrime

theorem sigma_point_ideal_injective [DecidableEq F] :
    Function.Injective (sigmaPointIdeal (W := W)) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · exact ((sigma_point_ideal_maximal (Point.some_ne_zero k)).ne_top
      (he.symm.trans Ideal.one_eq_top)).elim
  · exact ((sigma_point_ideal_maximal (Point.some_ne_zero h)).ne_top
      (he.trans Ideal.one_eq_top)).elim
  · apply Point.toClass_injective
    rw [Point.toClass_some, Point.toClass_some]
    have hu : XYIdeal' (W := W) h = XYIdeal' (W := W) k := by
      apply Units.ext
      exact congrArg (fun I : Ideal W.CoordinateRing =>
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) he
    rw [hu]

end Q484.Signed
