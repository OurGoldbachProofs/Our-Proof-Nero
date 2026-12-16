import Q484.Signed.SigmaOriginPullDX
import Q484.Signed.SigmaPullODE

namespace Q484.Signed

theorem sigma_origin_pull_dy {K : Type*} [Field K] [CharZero K]
    (E : WeierstrassCurve K) (l : K) (x y : LaurentSeries K) (ny : y ≠ 0)
    (he : y^2 = x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 +
      algebraMap K (LaurentSeries K) E.a₄*x + algebraMap K (LaurentSeries K) E.a₆)
    (hx : sigmaLaurentD K x = algebraMap K (LaurentSeries K) l * (2*y)) :
    sigmaLaurentD K y = algebraMap K (LaurentSeries K) l *
      (3*x^2 + 2*algebraMap K (LaurentSeries K) E.a₂*x + algebraMap K (LaurentSeries K) E.a₄) := by
  have h2 : (2 : LaurentSeries K) ≠ 0 := by
    have hn : algebraMap K (LaurentSeries K) (2 : K) ≠ 0 := fun h =>
      (show (2 : K) ≠ 0 by norm_num) ((algebraMap K (LaurentSeries K)).injective (h.trans (map_zero _).symm))
    simpa only [map_ofNat] using hn
  have h := congrArg (sigmaLaurentD K) he
  have hc (c : K) : sigmaLaurentD K (algebraMap K (LaurentSeries K) c) = 0 :=
    Derivation.map_algebraMap _ _
  simp only [pow_succ x 2,pow_two,Derivation.leibniz,smul_eq_mul,map_add,hx,hc] at h
  apply mul_right_cancel₀ (mul_ne_zero h2 ny)
  linear_combination h

end Q484.Signed
