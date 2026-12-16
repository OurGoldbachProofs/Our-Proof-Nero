import Q473Plus.Lie.LatticeLine
import Q473Plus.Lie.ScalarImage
namespace Q473Plus.Lie
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem integral_line_false {p : ℕ} [Fact p.Prime] {A T M I K V H : Type}
    [Ring A] [Algebra ℤ_[p] A] [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Fintype I]
    [Field K] [Algebra ℚ_[p] K] [AddCommGroup V] [Module K V]
    [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    [Group H]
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
    (B : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (rep : ∀ x y, σ (B x y) = σ x * σ y - σ y * σ x)
    (m : ℕ) (v : V) (hv : v ≠ 0)
    (van : ∀ y ∈ layer B ⊤ m, E (ι (σ y)) v = 0) : False := by
  let f := fun x => E (ι (σ x))
  have comm (x y : M) : f (B x y) = f x * f y - f y * f x := by
    simp only [f,rep,map_sub,map_mul]
  obtain ⟨S,mem,hS⟩ := scalar_image B f comm m v van
  exact lattice_line_false ι cont inj small hn c b ρ σ close π U D sub dev red logs E scalar
    forbid (LieAlgebra.ad K S).toLinearMap S.toSubmodule.subtype
    (fun x y z => leibniz_lie x y z) (fun _ _ => rfl) m v hv hS
    (fun x => ⟨⟨f x,mem x⟩,rfl⟩)

end Q473Plus.Lie
