import Q484.Criterion.RationalSection

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Module

theorem rational_section_complexify {σ : Type} [Fintype σ] {k : ℕ}
    (F : Set ((Fin k → σ) → ℤ)) (c : (Fin k → σ) → ℚ) :
    equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap =
      Submodule.span ℂ ((fun v : (Fin k → σ) → ℚ => fun i => (v i : ℂ)) ''
        ((equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) :
          Submodule ℚ ((Fin k → σ) → ℚ)) : Set _)) := by
  classical
  obtain ⟨g,m,hm,he⟩ := clear_rational_functional (rationalFunctional ℚ c)
  have hc (i : Fin k → σ) : (g i : ℂ) = (m : ℂ) * (c i : ℂ) := by
    have h : (g i : ℚ) = (m : ℚ) * c i := by
      simpa [integralForm_apply, rationalFunctional, Pi.single_apply, nsmul_eq_mul] using
        he (Pi.single i 1)
    exact_mod_cast h
  have hC (x : (Fin k → σ) → ℂ) : integralForm ℂ g x =
      (m : ℂ) * (continuousRationalFunctional ℂ c).toLinearMap x := by
    rw [integralForm_apply]
    change _ = (m : ℂ) * ∑ i, (c i : ℂ) * x i
    simp only [hc, mul_assoc, Finset.mul_sum]
  have hQ : equationSpace ℚ (insert g F) =
      equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert,
      he, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, hm.ne', false_or]
    exact and_comm
  have hE : equationSpace ℂ (insert g F) =
      equationSpace ℂ F ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, equationSpace_iff, Set.forall_mem_insert,
      hC, mul_eq_zero, Nat.cast_eq_zero, hm.ne', false_or]
    exact and_comm
  rw [← hQ, ← hE, equationSpace_complexify]

end Q484.Criterion
