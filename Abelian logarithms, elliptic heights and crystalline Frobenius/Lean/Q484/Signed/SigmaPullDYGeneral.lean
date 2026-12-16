import Mathlib

namespace Q484.Signed

theorem sigma_pull_dy_general {K : Type*} [Field K] [CharZero K]
    {U : Type*} [Field U] [Algebra K U]
    (E : WeierstrassCurve K) (D : Derivation K U U) (l x y : U) (ny : y ≠ 0)
    (he : y^2 = x^3 + algebraMap K U E.a₂*x^2 +
      algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (hx : D x = l * (2*y)) :
    D y = l *
      (3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄) := by
  have h2 : (2 : U) ≠ 0 := by
    have hn : algebraMap K U (2 : K) ≠ 0 := fun h =>
      (show (2 : K) ≠ 0 by norm_num) ((algebraMap K U).injective (h.trans (map_zero _).symm))
    simpa only [map_ofNat] using hn
  have h := congrArg D he
  have hc (c : K) : D (algebraMap K U c) = 0 :=
    Derivation.map_algebraMap _ _
  simp only [pow_succ x 2,pow_two,Derivation.leibniz,smul_eq_mul,map_add,hx,hc] at h
  apply mul_right_cancel₀ (mul_ne_zero h2 ny)
  linear_combination h

end Q484.Signed
