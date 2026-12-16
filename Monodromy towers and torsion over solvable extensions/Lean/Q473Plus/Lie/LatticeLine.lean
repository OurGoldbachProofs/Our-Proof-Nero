import Q473Plus.Lie.ElementLift
import Q473Plus.Lie.NearLine
namespace Q473Plus.Lie
open NormedSpace

theorem lattice_line_false {p : ℕ} [Fact p.Prime] {A T M I K V L H : Type}
    [Ring A] [Algebra ℤ_[p] A] [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Fintype I]
    [Field K] [Algebra ℚ_[p] K] [AddCommGroup V] [Module K V]
    [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    [AddCommGroup L] [Module K L] [Group H]
    (ι : A →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : A, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (b : Module.Basis I ℤ_[p] M)
    (ρ σ : M →ₗ[ℤ_[p]] A)
    (close : ∀ i, ∃ z : A, σ (b i) - ρ (b i) = (p : ℤ_[p])^(n+c) • z)
    (π : Aˣ →* H) (U D : Subgroup Aˣ) (sub : U ≤ D)
    (dev : ∀ u : Aˣ, (∃ z : A, (u : A)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : Aˣ, (∃ z : A, (u : A)-(g : A) = (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : A, ρ x = (p : ℤ_[p])^c • X ∧
      (∃ a : A, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : A))
    (E : T →+* Module.End K V)
    (scalar : ∀ c : ℚ_[p], E (algebraMap ℚ_[p] T c) =
      algebraMap K (Module.End K V) (algebraMap ℚ_[p] K c))
    (forbid : ∀ W : Subgroup Aˣ, W ≤ D → W.map π = U.map π →
      ∀ x : V, x ≠ 0 → ¬ ∀ g ∈ W, ∃ c : K, E (ι (g : A)) x = c • x)
    (B : L →ₗ[K] L →ₗ[K] L) (R : L →ₗ[K] Module.End K V)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (rep : ∀ x y, R (B x y) = R x * R y - R y * R x)
    (m : ℕ) (v : V) (hv : v ≠ 0) (van : ∀ y ∈ layer B ⊤ m, R y v = 0)
    (image : ∀ x : M, ∃ l : L, E (ι (σ x)) = R l) : False := by
  let τ := E.toMonoidHom.comp (ι.toMonoidHom.comp (Units.coeHom A))
  apply near_line_false π U D sub τ forbid E scalar B R jac rep m v hv van
  intro g hg
  obtain ⟨x,X,hx,hs,he⟩ := logs g hg
  obtain ⟨u,hu,hg',Y,eu,ey⟩ := element_lift ι cont inj small hn c b ρ σ close g x X hx hs he
  refine ⟨u,dev u hu,red u g hg',ι Y,congrArg E eu,?_⟩
  obtain ⟨l,hl⟩ := image x
  have pow : (p : K)^c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have eq : (p : K)^c • E (ι Y) = R l := by
    rw [← hl,ey,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul]
  exact ⟨((p : K)^c)⁻¹ • l,by rw [map_smul,← eq,inv_smul_smul₀ pow]⟩

end Q473Plus.Lie
