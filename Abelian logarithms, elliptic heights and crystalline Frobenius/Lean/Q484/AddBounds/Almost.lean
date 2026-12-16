import Mathlib

namespace Q484.AddBounds

open Filter NumberField MvPolynomial

variable {K α ι : Type*} [Field K] [NumberField K] [Finite α]

/-- Section 3.2. Outside a common finite set of finite places every nonzero
coefficient of every polynomial representative is a local unit. -/
theorem almost_coeff_eq_one (p : α → MvPolynomial ι K) :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ a, ∀ d ∈ (p a).support,
      v ((p a).coeff d) = 1 := by
  apply eventually_all.mpr
  intro a
  apply (eventually_all_finset (p a).support).mpr
  intro d hd
  have h : (p a).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  exact FinitePlace.hasFiniteMulSupport h

theorem almost_coeff_le_one (p : α → MvPolynomial ι K) :
    ∀ᶠ v : FinitePlace K in cofinite, ∀ a, ∀ d ∈ (p a).support,
      v ((p a).coeff d) ≤ 1 :=
  (almost_coeff_eq_one p).mono fun _ hv a d hd => (hv a d hd).le

end Q484.AddBounds
