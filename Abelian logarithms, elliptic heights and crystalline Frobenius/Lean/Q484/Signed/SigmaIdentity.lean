import Q484.Signed.SigmaRatio
import Q484.Signed.SigmaClass
import Q484.Signed.SigmaExp
import Q484.Signed.SigmaUnit
import Q484.Signed.SigmaODE

namespace Q484.Signed
open PowerSeries

/-- The squared sigma identity in the completed local ring. The two
second logarithmic derivatives have been cleared by a common denominator.
Their regular difference represents the indicated de Rham class. -/
theorem sigma_squared_identity {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {ω η xf : V} {l v μ n c : K}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hn : l * v = n)
    (hc : c • ω = (-2 * l ^ 2) • xf + (2 * n) • η)
    {A B a b T U W : PowerSeries K}
    (hA : A = X ^ 2 * a) (hB : B = X ^ 2 * b)
    (he : constantCoeff a = constantCoeff b) (hb : constantCoeff b ≠ 0)
    (heA : sigmaEven A) (heB : sigmaEven B)
    (ht : T ≠ 0) (ha : T * sigmaCurv A = U * A^2) (hd : T * sigmaCurv B = W * B^2)
    (hdiff : U - W = T * C c) : A = sigmaExp (-2 * l * μ) * B := by
  obtain ⟨w, hw, hw0, hw1, hB0⟩ := sigma_even_unit hA hB he hb heA heB
  have hcurv := sigmaCurv_ratio hw hB0 ht ha hd hdiff
  have eq := sigma_ode_unique hw0 hw1 hcurv (sigmaExp_constantCoeff c) (sigmaExp_derivative c)
  rw [← hw, eq, sigma_class_constant hω hp hn hc]

end Q484.Signed
