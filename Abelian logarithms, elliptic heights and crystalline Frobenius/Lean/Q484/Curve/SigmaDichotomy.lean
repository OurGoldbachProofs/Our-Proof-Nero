import Q484.Curve.SigmaUnequalDimension
import Q484.Curve.SigmaBalancedDimension
import Q484.Curve.SigmaOrbitRigidity
import Q484.Curve.SigmaMaximum

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem sigmaDichotomy {F D E σ M G : Type*} [Field F] [CharZero F] [Algebra F ℂ]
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
    (period : M →ₗ[ℚ] (Fin g → ℂ)) (span : Submodule.span ℂ (Set.range period) = ⊤)
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)
    (hm : finrank ℚ M = 2*g)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (P : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin g → ℂ))
    (detect : ∀ x y, P x = P y → H x = H y)
    (pure : ∀ x : M, P ((1 : ℂ) ⊗ₜ[ℚ] x) = period x)
    (faith : ∀ u v : E, (∀ x : M, u • x = v • x) → u = v)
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
  classical
  by_cases eq : ∀ s t, a s = a t
  · obtain ⟨i,hi⟩ := small
    have all (s : σ) : m*n < a s := by rw [eq s i]; exact hi
    have natural (u : E) (x : M) : P ((1 : ℂ) ⊗ₜ[ℚ] (u • x)) =
        (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ P ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      rw [pure,pure,nat]
    rcases sigmaBalancedDimension a T ρ inc W compat all H swap P detect natural faith with h|h
    · exact Or.inl h
    refine Or.inr ⟨h,fun s => ?_⟩
    have hs : g = Fintype.card σ * (n * a s) := by
      rw [hg]
      calc
        _ = ∑ _ : σ, n * a s := Finset.sum_congr rfl fun t _ => by rw [eq t s]
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [hs,hd]
    ring
  · exact Or.inl (sigmaUnequalDimension a T ρ inc W compat hg hd small eq period span nat hm
      act fixed fin reg transport)

end Q484.Curve
