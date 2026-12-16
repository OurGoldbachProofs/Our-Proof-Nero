import Q484.Tensor.PadicAction
import Q484.Tensor.LowerEF

namespace Q484.Tensor
open NumberField IsDedekindDomain Module
variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]

theorem actual_completion_degrees
    [hmax : (Ideal.span {(p : ℤ)}).IsMaximal]
    (hp : Ideal.span {(p : ℤ)} ≠ ⊥) :
    ∃ _ : ∀ w, Algebra ℚ_[p] ((completionPrime K hp w).adicCompletion K),
      (∀ w, ContinuousSMul ℚ_[p] ((completionPrime K hp w).adicCompletion K)) ∧
      (∀ w, Module.Finite ℚ_[p] ((completionPrime K hp w).adicCompletion K)) ∧
      ∀ w : ↥(primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)),
        finrank ℚ_[p] ((completionPrime K hp w).adicCompletion K) =
        (Ideal.span {(p : ℤ)}).ramificationIdx' w.val *
          (Ideal.span {(p : ℤ)}).inertiaDeg' w.val := by
  have hl : ∀ w, (completionPrime K hp w).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    fun w => ((mem_primesOverFinset_iff hp (𝓞 K)).mp w.prop).2
  have h := fun w => padic_completion_action p (completionPrime K hp w)
  letI al := fun w => (h w).choose
  haveI hc : ∀ w, ContinuousSMul ℚ_[p] ((completionPrime K hp w).adicCompletion K) :=
    fun w => (h w).choose_spec
  haveI hf : ∀ w, Module.Finite ℚ_[p] ((completionPrime K hp w).adicCompletion K) :=
    fun w => padic_completion_finite p (completionPrime K hp w)
  refine ⟨al, hc, hf, ?_⟩
  exact finite_completion_eq_ef K hp ℚ_[p]
    (fun w => completion_degree_lower p (completionPrime K hp w))

end Q484.Tensor
