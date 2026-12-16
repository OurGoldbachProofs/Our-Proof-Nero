import Q473Plus.Lie.Quadratic
namespace Q473Plus.Lie
open MvPolynomial

theorem covariant_zero {K V τ : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : τ → V →ₗ[K] V →ₗ[K] K) (L : τ → V →ₗ[K] K) (A : V →ₗ[K] V)
    (cov : ∀ t, ∃ u, ∀ z, B t (A z) z + B t z (A z) - L t (A z) = B u z z - L u z)
    (f : V →ₗ[K] K) (hf : ∀ z, (∀ t, B t z z = L t z) → f z = 0)
    (z : V) (hz : ∀ t, B t z z = L t z) : f (A z) = 0 := by
  let e := Module.finBasis K V
  let F := fun t => quadPoly e (B t) - linPoly e (L t)
  have stable : ∀ a ∈ Set.range F, vecDeriv e A a ∈ Ideal.span (Set.range F) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := cov t
    apply Ideal.subset_span
    refine ⟨u,?_⟩
    apply MvPolynomial.funext
    intro x
    change aeval x (F u) = aeval x (vecDeriv e A (F t))
    simp only [F,map_sub,quadEval,linEval,quadTangent,linTangent,hu]
  have hv : ∀ x : Fin (Module.finrank K V) → K,
      (∀ a ∈ Set.range F, aeval x a = 0) → aeval x (linPoly e f) = 0 := by
    intro x hx
    rw [linEval]
    apply hf
    intro t
    simpa only [F,map_sub,quadEval,linEval,sub_eq_zero] using hx _ ⟨t,rfl⟩
  have h := tangent_zero _ _ stable _ hv (e.equivFun z) (by
    rintro _ ⟨t,rfl⟩
    simp only [F,map_sub,quadEval,linEval,LinearEquiv.symm_apply_apply,hz,sub_self])
  simpa only [linTangent,LinearEquiv.symm_apply_apply] using h

end Q473Plus.Lie
