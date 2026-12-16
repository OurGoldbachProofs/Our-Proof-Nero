import Q484.Signed.SigmaLaurentDerivation

namespace Q484.Signed

set_option maxHeartbeats 900000 in
theorem sigma_pull_ode {K : Type*} [Field K] (E : WeierstrassCurve K) (l : K)
    (x y : LaurentSeries K) (ny : y ≠ 0)
    (he : y^2 = x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 +
      algebraMap K (LaurentSeries K) E.a₄*x + algebraMap K (LaurentSeries K) E.a₆)
    (hx : sigmaLaurentD K x = algebraMap K (LaurentSeries K) l * (2*y))
    (hy : sigmaLaurentD K y = algebraMap K (LaurentSeries K) l *
      (3*x^2 + 2*algebraMap K (LaurentSeries K) E.a₂*x + algebraMap K (LaurentSeries K) E.a₄)) :
    let t := -x/y
    let w := -1/y
    sigmaLaurentD K t = algebraMap K (LaurentSeries K) l *
      (1 - algebraMap K (LaurentSeries K) E.a₂*t^2 -
        2*algebraMap K (LaurentSeries K) E.a₄*t*w - 3*algebraMap K (LaurentSeries K) E.a₆*w^2) ∧
    sigmaLaurentD K w = algebraMap K (LaurentSeries K) l *
      (3*t^2 + 2*algebraMap K (LaurentSeries K) E.a₂*t*w + algebraMap K (LaurentSeries K) E.a₄*w^2) := by
  dsimp only
  constructor
  · rw [div_eq_mul_inv, Derivation.leibniz, map_neg, Derivation.leibniz_inv, hx, hy]
    simp only [smul_eq_mul]
    apply mul_right_cancel₀ (pow_ne_zero 2 ny)
    linear_combination (norm := (field_simp; ring)) (-3 * algebraMap K (LaurentSeries K) l) * he
  · rw [neg_div, one_div, map_neg, Derivation.leibniz_inv, hy]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring

end Q484.Signed
