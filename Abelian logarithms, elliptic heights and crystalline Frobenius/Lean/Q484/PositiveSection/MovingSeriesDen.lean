import Q484.PositiveSection.MovingSeriesDenSum
import Q484.General.MovingJet

namespace Q484.PositiveSection
open Q484.General MvPolynomial
variable {K V I J L : Type*} [Field K] [Fintype I]

variable [DecidableEq I]

theorem movingSeriesDen (T : ℕ) (A : Matrix I I (MvPolynomial V K)) (c : ℕ)
    (ha : ∀ i j a, (c : K) * (A i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (i j : I) (a : V →₀ ℕ) :
    ((c^T * T.factorial : ℕ) : K) * ((movingSeries T A) i j).coeff a ∈
      (integralClosure ℤ K).toSubring :=
  movingSeriesDen_sum T A c ha i j a

#print axioms movingSeriesDen
end Q484.PositiveSection
