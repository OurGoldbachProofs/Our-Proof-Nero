import Q473Plus.Effect.RegularSearch
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K R Ω X : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]

theorem chart_sections (T : ℕ → Submodule K R) (ev : X → R →ₐ[K] Ω)
    (localData : ∀ x, ∃ f s t : R, ev x f ≠ 0 ∧
      (∃ n : ℕ, f^n * (s*t-1) = 0) ∧ ∃ b k : ℕ, f^k * s ∈ T b) :
    ∀ x, ∃ b, ∃ s ∈ T b, ev x s ≠ 0 := by
  intro x
  obtain ⟨f,s,t,hf,⟨n,hn⟩,b,k,hk⟩ := localData x
  have h := congrArg (ev x) hn
  rw [map_mul,map_pow,map_sub,map_mul,map_one,map_zero] at h
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero n hf))
  refine ⟨b,f^k*s,hk,?_⟩
  rw [map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero k hf) (left_ne_zero_of_mul (hu.symm ▸ one_ne_zero))

theorem test_sections {ι : Type} (z : ι → R) (ev : R →ₐ[K] Ω) :
    (∃ s ∈ Submodule.span K (Set.range z), ev s ≠ 0) ↔ ∃ i, ev (z i) ≠ 0 := by
  constructor
  · rintro ⟨s,hs,h⟩
    by_contra! hh
    have ker : Submodule.span K (Set.range z) ≤ LinearMap.ker ev.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hh i
    exact h (ker hs)
  · rintro ⟨i,h⟩
    exact ⟨z i,Submodule.subset_span ⟨i,rfl⟩,h⟩
end Q473Plus.Effect
