import Q484.Signed.SigmaBernardi
import Q484.Signed.SigmaEvaluation

namespace Q484.Signed
open PowerSeries

theorem sigma_disc {K V : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup V] [Module K V] {ω η xf : V} {l v μ c : K} {n : ℕ}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hn : l * v = n)
    (hc : c • ω = (-2 * l ^ 2) • xf + (2 * (n : K)) • η)
    {F G N D B a b T U W P Q : PowerSeries K}
    (hA : F^2 = X ^ 2 * a) (hB : B = X ^ 2 * b)
    (he : constantCoeff a = constantCoeff b) (hb : constantCoeff b ≠ 0)
    (heA : sigmaEven (F^2)) (heB : sigmaEven B)
    (ht : T ≠ 0) (hf : T * sigmaCurv F = U * F^2) (hg : T * sigmaCurv G = W * G^2)
    (hN : T * sigmaCurv N = P * N^2) (hd : T * sigmaCurv D = Q * D^2)
    (hD : D ≠ 0) (hR : B * D = N * G^(2*n))
    (hdiff : 2 * U - (P + (2 * (n : PowerSeries K)) * W - Q) = T * C c)
    {x S R s : K}
    (hS : HasSum (fun k : ℕ => coeff k (F^2) * x ^ k) (S^2))
    (hs : HasSum (fun k : ℕ => coeff k B * x ^ k) (R * s^(2*n)))
    (hu : Summable (fun k : ℕ => ‖coeff k (sigmaExp (-2*l*μ)) * x ^ k‖))
    (hv : Summable (fun k : ℕ => ‖coeff k B * x ^ k‖)) :
    S^2 = R * s^(2*n) * NormedSpace.exp (-l * μ * x^2) := by
  obtain ⟨h₁,h₂⟩ := sigmaCurv_bernardi hf hg hN hd hD hR
  have eq := sigma_squared_identity hω hp hn hc hA hB he hb heA heB ht h₁ h₂ hdiff
  have h := sigma_evaluation eq hS hs hu hv
  rw [show -2*l*μ*x^2/2 = -l*μ*x^2 by ring, mul_comm] at h
  exact h

end Q484.Signed
