import Q484.Curve.SigmaBalancedSpan

namespace Q484.Curve
open scoped TensorProduct
variable {F D E σ : Type*} [Field F] [CharZero F]
    [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    {n d m : ℕ} (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)

include act in
theorem sigmaFieldSpace_of_span (u : E)
    (hu : ρ u ∈ Submodule.span F (Set.range fun t => ρ (inc t))) :
    u ∈ sigmaFieldSpace m n a ρ (simpleProjection a T) := by
  intro s _
  suffices h : ∀ f ∈ Submodule.span F (Set.range fun t => ρ (inc t)),
      ∃ c : Matrix (Fin n) (Fin n) F, ∀ x,
        simpleProjection a T s (f x) = c * simpleProjection a T s x from h _ hu
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t,rfl⟩ := hf
    exact ⟨_,act t s⟩
  | zero => exact ⟨0,fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c,hc⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨c+b,fun x => by rw [LinearMap.add_apply,map_add,hc,hb,Matrix.add_mul]⟩
  | smul r f _ hf =>
    obtain ⟨c,hc⟩ := hf
    exact ⟨r • c,fun x => by rw [LinearMap.smul_apply,map_smul,hc,Matrix.smul_mul]⟩

include act in
theorem sigmaFullSpaceOfRange
    (eq : sigmaFieldSpace m n a ρ (simpleProjection a T) = inc.range) (u : E) :
    u ∈ sigmaFieldSpace m n a ρ (simpleProjection a T) ↔
      ρ u ∈ Submodule.span F (Set.range fun t => ρ (inc t)) := by
  refine ⟨?_,sigmaFieldSpace_of_span a T ρ inc W act u⟩
  rw [eq]
  rintro ⟨t,rfl⟩
  exact Submodule.subset_span ⟨t,rfl⟩

include act in
theorem sigmaFullSpace [Fintype σ]
    (h : (∀ s, m*n < a s) ∨ sigmaFieldSpace m n a ρ (simpleProjection a T) = inc.range)
    (u : E) :
    u ∈ sigmaFieldSpace m n a ρ (simpleProjection a T) ↔
      ρ u ∈ Submodule.span F (Set.range fun t => ρ (inc t)) := by
  rcases h with small | eq
  · exact ⟨sigmaBalancedSpan a T ρ inc W act small u, sigmaFieldSpace_of_span a T ρ inc W act u⟩
  · exact sigmaFullSpaceOfRange a T ρ inc W act eq u

end Q484.Curve
