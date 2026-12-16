import Q473Plus.Lie.KernelLine
import Q473Plus.Lie.ExpLine
namespace Q473Plus.Lie
open NormedSpace

theorem near_line_false {p : ℕ} [Fact p.Prime] {A K V L G H : Type}
    [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [FiniteDimensional ℚ_[p] A] [Algebra ℚ A]
    [Field K] [Algebra ℚ_[p] K] [AddCommGroup V] [Module K V]
    [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    [AddCommGroup L] [Module K L] [Group G] [Group H]
    (π : G →* H) (U D : Subgroup G) (sub : U ≤ D)
    (τ : G →* Module.End K V)
    (forbid : ∀ W : Subgroup G, W ≤ D → W.map π = U.map π →
      ∀ x : V, x ≠ 0 → ¬ ∀ g ∈ W, ∃ c : K, τ g x = c • x)
    (E : A →+* Module.End K V)
    (scalar : ∀ c : ℚ_[p], E (algebraMap ℚ_[p] A c) =
      algebraMap K (Module.End K V) (algebraMap ℚ_[p] K c))
    (B : L →ₗ[K] L →ₗ[K] L) (ρ : L →ₗ[K] Module.End K V)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (rep : ∀ x y, ρ (B x y) = ρ x * ρ y - ρ y * ρ x)
    (n : ℕ) (v : V) (hv : v ≠ 0) (van : ∀ y ∈ layer B ⊤ n, ρ y v = 0)
    (near : ∀ g ∈ U, ∃ z ∈ D, π z = π g ∧ ∃ y : A, τ z = E (exp y) ∧
      ∃ l : L, E y = ρ l) : False := by
  obtain ⟨w,hw,he⟩ := kernel_line B ρ jac rep n v hv van
  apply no_comparison_line π U D sub τ forbid w hw
  intro g hg
  obtain ⟨z,hz,eq,y,ey,l,el⟩ := near g hg
  refine ⟨z,hz,eq,?_⟩
  rw [ey]
  exact exp_line E scalar w y (by rw [el]; exact he l)

end Q473Plus.Lie
