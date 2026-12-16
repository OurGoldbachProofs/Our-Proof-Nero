import Q484.Curve.SigmaGaloisBlocks

namespace Q484.Curve
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped TensorProduct

theorem sigmaGaloisTransport {F D E σ k : Type*} [Field F] [CharZero F] [Field k] [Algebra k F]
    [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    {n d : ℕ} [NeZero n] (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (compat : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (act : (F ≃ₐ[k] F) →* (E ≃ₐ[ℚ] E))
    (fixed : ∀ x, (∀ τ, act τ x = x) ↔ x ∈ inc.range)
    (semi : ∀ τ : F ≃ₐ[k] F, ∃ G : (Fin d → F) ≃ₛₗ[τ.toRingEquiv.toRingHom] (Fin d → F),
      ∀ u x, G (ρ u x) = ρ (act τ u) (G x)) :
    ∀ τ t, ∃ s, a s = a t ∧ ∀ u : E,
      (∀ x, simpleProjection a T s (ρ u x) = 0) →
        ∀ x, simpleProjection a T t (ρ (act τ u) x) = 0 := by
  intro τ t
  obtain ⟨G,hG⟩ := semi τ
  have comm (r : D) (x : Fin d → F) : G (ρ (inc r) x) = ρ (inc r) (G x) := by
    rw [hG,(fixed (inc r)).mpr ⟨r,rfl⟩ τ]
  obtain ⟨s,he,h⟩ := sigmaGaloisBlocks a T ρ inc W compat τ G comm t
  refine ⟨s,he,?_⟩
  intro u hu x
  obtain ⟨y,rfl⟩ := G.surjective x
  rw [← hG]
  exact (h _).mpr (hu y)

end Q484.Curve
