import Q484.Curve.SigmaSubalgebraDimension
import Q484.Curve.SigmaBalancedSpan
import Q484.Curve.SigmaCoefficientDimension

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaBalancedDimension {F D E σ M : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Nontrivial E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Fintype σ]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M] [IsScalarTower ℚ E M]
    {n d m : ℕ} (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (small : ∀ s, m*n < a s)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin d → ℂ))
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ (u : E) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (u • x)) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (faith : ∀ u v : E, (∀ x : M, u • x = v • x) → u = v) :
    let S := sigmaFieldSpace m n a ρ (simpleProjection a T)
    S = inc.range ∨ finrank ℚ S.toSubmodule = 2 * finrank ℚ D := by
  let S := sigmaFieldSpace m n a ρ (simpleProjection a T)
  have incl : inc.range ≤ S := by
    rintro _ ⟨t,rfl⟩
    exact fun s _ => ⟨W ((1 : F) ⊗ₜ[ℚ] t) s,act t s⟩
  exact sigmaSubalgebraDimension S ρ inc incl
    (fun r => sigmaBalancedSpan a T ρ inc W act small r.val r.property)
    H swap period detect natural faith

end Q484.Curve
