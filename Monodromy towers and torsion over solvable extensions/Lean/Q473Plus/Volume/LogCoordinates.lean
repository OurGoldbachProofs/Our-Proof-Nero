import Q473Plus.Volume.NilpotentLog
import Q473Plus.Volume.UniformLogs

namespace Q473Plus.Volume

variable {R G I κ : Type} [Ring R] [Algebra ℚ R] [Group G] [Fintype I]

noncomputable def rayLog (ρ : G →* R) (T : G) (b N : ℕ) : R :=
  (b : ℚ)⁻¹ • truncatedLog (ρ (T ^ b) - 1) N

theorem uniform_ray_log_zero (ρ : G →* R) (faithful : Function.Injective ρ)
    (T : I → G) (b N : I → ℕ) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, IsNilpotent (ρ (T i ^ b i) - 1))
    (forms : κ → R →ₗ[ℚ] ℚ) (separates : ∀ x, (∀ k, forms k x = 0) → x = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, (∀ k, forms k (rayLog ρ (T i) (b i) (N i)) = 0) →
      T i ^ m = 1 := by
  apply uniform_zero_logs T (fun i => rayLog ρ (T i) (b i) (N i)) forms separates
  intro i hi
  apply quasiunipotent_finite_of_log_zero ρ faithful (T i) (b i) (hb i) (hu i) (N := N i)
  have hn : (b i : ℚ) ≠ 0 := by exact_mod_cast (hb i).ne'
  unfold rayLog at hi
  exact (smul_eq_zero.mp hi).resolve_left (inv_ne_zero hn)

end Q473Plus.Volume
