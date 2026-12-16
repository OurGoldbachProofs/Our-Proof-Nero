import Q484.Crystal.GenericJ

namespace Q484.Crystal

/-- Only the power-map lifting assertion in the manuscript is required.
The uniformization is written on geometric points, and evaluation on
geometric points is assumed faithful. -/
theorem scalar_from_power_lifts {L E R : Type*} [Field L] [AddCommGroup E]
    [Ring R] [Module R E] [FaithfulSMul R E]
    (π : Lˣ → E) (surj : Function.Surjective π)
    (power : ∀ x (n : ℤ), π (x ^ n) = n • π x)
    (lifts : ∀ r : R, ∃ n : ℤ, ∀ x, r • π x = π (x ^ n))
    (r : R) : ∃ n : ℤ, r = (n : R) := by
  obtain ⟨n, hn⟩ := lifts r
  refine ⟨n, eq_of_smul_eq_smul fun y : E => ?_⟩
  obtain ⟨x, rfl⟩ := surj y
  rw [hn, power, Int.cast_smul_eq_zsmul]

/-- After faithful base extension, equal branches would specialize
a power-map lift to the prescribed non-scalar translate. -/
theorem branches_of_power_lifts {L E R S T U : Type*} [Field L] [AddCommGroup E]
    [Ring R] [Ring S] [Ring T] [Module R E] [FaithfulSMul R E]
    (π : Lˣ → E) (surj : Function.Surjective π)
    (power : ∀ x (n : ℤ), π (x ^ n) = n • π x)
    (lifts : ∀ r : R, ∃ n : ℤ, ∀ x, r • π x = π (x ^ n))
    (base : S →+* R) (faithful : Function.Injective base)
    (specialize : S →+* T) (α : T) (hα : ∀ n : ℤ, α ≠ n) (m : ℤ)
    (l r : U) (lift : l = r → ∃ x : S, specialize x = α + (m : T)) :
    l ≠ r :=
  nonscalar_forces_distinct specialize
    (scalar_of_tate base faithful (scalar_from_power_lifts π surj power lifts)) α hα m l r lift

end Q484.Crystal
