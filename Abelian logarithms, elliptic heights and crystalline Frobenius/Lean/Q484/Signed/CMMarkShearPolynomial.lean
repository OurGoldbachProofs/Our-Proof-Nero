import Q484.Signed.CMMarkParameterShear
import Q484.Crystal.Columns

namespace Q484.Signed
open Q484.Crystal Polynomial
noncomputable section

variable {K I J : Type} [CommRing K]

def cmShearPolynomial (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) : Col I J → Polynomial (MvPolynomial (Col I J) K)
  | .scalar => C (MvPolynomial.X .scalar)
  | .moving a b => C (MvPolynomial.X (.moving a b))
  | .fixed a b => C (MvPolynomial.X (.fixed a b))
  | .log k a => cmTranslationShear X (C (MvPolynomial.C n)) (C (MvPolynomial.C (l k a)))
      (C (MvPolynomial.X .scalar)) (C (MvPolynomial.X (.log k a)))
  | .center j => cmCentralShear X (C (MvPolynomial.C n)) (C (MvPolynomial.C (g j)))
      (C (MvPolynomial.C (χ j))) (C (MvPolynomial.C (q j)))
      (C (MvPolynomial.C (l (i j) 0))) (C (MvPolynomial.C (l (i j) 1)))
      (C (MvPolynomial.X .scalar)) (C (MvPolynomial.X (.log (i j) 1)))
      (C (MvPolynomial.X (.center j)))

theorem cm_shear_polynomial_one (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) (u : Col I J) :
    (cmShearPolynomial i n l g χ q u).eval 1 = MvPolynomial.X u := by
  cases u <;> simp [cmShearPolynomial, cmTranslationShear, cmCentralShear]

theorem cm_shear_polynomial_degree (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) (u : Col I J) :
    (cmShearPolynomial i n l g χ q u).natDegree ≤ 2 := by
  cases u <;> simp only [cmShearPolynomial, cmTranslationShear, cmCentralShear] <;>
    compute_degree!

end
end Q484.Signed

