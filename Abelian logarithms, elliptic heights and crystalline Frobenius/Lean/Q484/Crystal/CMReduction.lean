import Q484.Crystal.FrobeniusPower
import Q484.Crystal.QuadraticComm
import Q484.Crystal.TwoRoots

namespace Q484.Crystal

open Polynomial

/-- The two split-place valuations and the finite-field descent of each
endomorphism identify the whole special-fibre rational endomorphism algebra.
Only the quadratic equation for each endomorphism is used. -/
theorem cm_reduction_surjective {K R Γ : Type*} [Field K] [Algebra ℚ K]
    [Ring R] [Algebra ℚ R] [LinearOrderedCommGroupWithZero Γ]
    (i : K →ₐ[ℚ] R) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π)
    (descent : ∀ y : R, ∃ m : ℕ, 0 < m ∧ Commute (i π ^ m) y)
    (quad : ∀ y : R, ∃ a b : ℚ, y ^ 2 = algebraMap ℚ R a * y + algebraMap ℚ R b) :
    Function.Surjective i := by
  intro y
  obtain ⟨m, hm, hc⟩ := descent y
  rw [← map_pow] at hc
  exact quadratic_comm i (π ^ m) y (frobenius_power_nonscalar v w same π sep m hm)
    hc (quad _) (quad _) (quad _)

theorem root_in_cm_field {K R : Type*} [Field K] [Algebra ℚ K]
    [Ring R] [Nontrivial R] [Algebra ℚ R] (i : K →ₐ[ℚ] R)
    (hi : Function.Surjective i) (p : Polynomial ℚ)
    (y : R) (hy : aeval y p = 0) : ∃ x : K, aeval x p = 0 := by
  obtain ⟨x,rfl⟩ := hi y
  refine ⟨x, i.injective ?_⟩
  change i (aeval x p) = i 0
  rw [map_zero, ← aeval_algHom_apply]
  exact hy

end Q484.Crystal

