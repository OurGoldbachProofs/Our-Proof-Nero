import Q484.Signed.SigmaDisc
import Q484.Signed.SigmaNormal

namespace Q484.Signed
open PowerSeries

/-- In the origin chart the only denominator used is X². The hypothesis
atZero is the expansion of the regular function after computing its class. -/
theorem sigma_curve {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    {F G f g N D B U W P Q : PowerSeries K} {l μ : K} {n : ℕ}
    (hF : F = X * f) (hG : G = X * g) (hf : sigmaEven f) (hg : sigmaEven g)
    (hcf : constantCoeff f = l) (hcg : constantCoeff g = 1)
    (hN : sigmaEven N) (hcN : constantCoeff N = l ^ 2)
    (hD : D = X ^ (2 * n - 2)) (hn : 0 < n)
    (he : B * D = N * G ^ (2 * n)) (hl : l ≠ 0)
    (h₁ : X^2 * sigmaCurv F = U * F^2) (h₂ : X^2 * sigmaCurv G = W * G^2)
    (h₃ : X^2 * sigmaCurv N = P * N^2) (h₄ : X^2 * sigmaCurv D = Q * D^2)
    (atZero : 2 * U - (P + (2 * (n : PowerSeries K)) * W - Q) = X^2 * C (-2*l*μ))
    {x S R s : K}
    (hS : HasSum (fun k : ℕ => coeff k (F^2) * x ^ k) (S^2))
    (hs : HasSum (fun k : ℕ => coeff k B * x ^ k) (R * s^(2*n)))
    (hu : Summable (fun k : ℕ => ‖coeff k (sigmaExp (-2*l*μ)) * x ^ k‖))
    (hv : Summable (fun k : ℕ => ‖coeff k B * x ^ k‖)) :
    S^2 = R * s^(2*n) * NormedSpace.exp (-l * μ * x^2) := by
  obtain ⟨a,b,hA,hB,hc,hb,heA,heB⟩ := sigma_normal hF hG hf hg hcf hcg hN hcN hD hn he hl
  have hD0 : D ≠ 0 := by rw [hD]; exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨h₅,h₆⟩ := sigmaCurv_bernardi h₁ h₂ h₃ h₄ hD0 he
  obtain ⟨w, hw, hw0, hw1, hB0⟩ := sigma_even_unit hA hB hc hb heA heB
  have hcurv := sigmaCurv_ratio hw hB0 (pow_ne_zero 2 PowerSeries.X_ne_zero) h₅ h₆ atZero
  have eq := sigma_ode_unique hw0 hw1 hcurv (sigmaExp_constantCoeff _) (sigmaExp_derivative _)
  rw [eq] at hw
  have h := sigma_evaluation hw.symm hS hs hu hv
  rw [show -2*l*μ*x^2/2 = -l*μ*x^2 by ring, mul_comm] at h
  exact h

end Q484.Signed
