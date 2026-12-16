import Q484.Curve.SigmaPeriodIntegral
import Q484.Curve.SigmaDichotomy
import Q484.Curve.SigmaPeriod
import Q484.Curve.SigmaBalancedDimension
import Q484.Curve.SigmaOrbitRigidity
import Q484.Curve.SigmaMaximum

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaPeriodDichotomy {F D E σ M G : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Nontrivial E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Fintype σ] [Group G]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M] [IsScalarTower ℚ E M]
    {n g m : ℕ} (a : σ → ℕ)
    (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin g → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (compat : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (hg : g = ∑ s, n * a s) (hd : finrank ℚ D = Fintype.card σ * n ^ 2)
    (small : ∃ s, m*n < a s)
    (period : M →ₗ[ℚ] (Fin g → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)

    (act : G →* (E ≃ₐ[ℚ] E))
    (fixed : ∀ x, (∀ τ, act τ x = x) ↔ x ∈ inc.range)
    (fin : ∀ e, (Set.range fun τ => act τ e).Finite)
    (reg : ∀ u : E, u ≠ 0 → ∃ v, u * v ≠ 0 ∧ (u*v)*(u*v) = u*v)
    (transport : ∀ τ t, ∃ s, a s = a t ∧ ∀ u : E,
      (∀ x, simpleProjection a T s (ρ u x) = 0) →
        ∀ x, simpleProjection a T t (ρ (act τ u) x) = 0) :
    let S := sigmaFieldSpace m n a ρ (simpleProjection a T)
    S = inc.range ∨
      (finrank ℚ S.toSubmodule = 2 * finrank ℚ D ∧ ∀ s, a s * finrank ℚ D = g*n) := by
  obtain ⟨span,H,P,pure,swap,_,fiber,_⟩ := sigmaPeriod period e he ρ nat
  have hm : finrank ℚ M = 2*g := by
    have h := e.finrank_eq
    rw [Module.finrank_baseChange,Module.finrank_prod] at h
    simpa [two_mul] using h
  have faith (u v : E) (h : ∀ x : M, u • x = v • x) : u = v := by
    have pos : 0 < finrank ℚ D := Module.finrank_pos
    letI : NeZero n := ⟨by intro h; simp [hd,h] at pos⟩
    obtain ⟨t,ht⟩ := small
    have eq := sigmaPeriodKernel ρ period span nat u v h
    apply sub_eq_zero.mp
    apply sigmaOrbitRigidity a T ρ inc act fixed fin reg transport t (Nat.zero_lt_of_lt ht)
    intro s _ x
    rw [map_sub,eq,sub_self,LinearMap.zero_apply,map_zero]
  exact sigmaDichotomy a T ρ inc W compat hg hd small period span nat hm H swap P
    (fun x y => (fiber x y).mp) pure faith act fixed fin reg transport

end Q484.Curve


