import Q484.Smooth.PhaseAction

namespace Q484.Smooth
open Q484.Compression MvPolynomial

theorem phaseAction_scalar {σ : Type*} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (m J : ℕ) (u : ℂ × (σ → ℂ)) :
    phaseAction full m J u = retainedMatrix full m J (polyMul
      (phaseCoupling (J + full.card * (m - 1))
        (fun k => Complex.exp u.1 * expWeight k) (phaseLinear u.2))) := by
  have h (n : ℕ) : phaseCoupling n (fun k => Complex.exp u.1 * expWeight k)
      (phaseLinear u.2) = C (Complex.exp u.1) *
        phaseCoupling n expWeight (phaseLinear u.2) := by
    simp only [phaseCoupling, map_mul, Finset.mul_sum, mul_assoc]
  rw [phaseAction, h]
  generalize phaseCoupling _ expWeight (phaseLinear u.2) = P
  ext a b : 1
  change Complex.exp u.1 * (P * monomial b.val.val 1).coeff a.val.val =
    (C (Complex.exp u.1) * P * monomial b.val.val 1).coeff a.val.val
  rw [mul_assoc, coeff_C_mul]

end Q484.Smooth
