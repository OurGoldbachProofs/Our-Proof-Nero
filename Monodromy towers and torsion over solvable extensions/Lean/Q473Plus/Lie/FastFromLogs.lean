import Q473Plus.Lie.NoLineDetect
import Q473Plus.Lie.DerivedGrowth
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
theorem fast_from_logs {p d : ℕ} [Fact p.Prime] {T M K H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K] [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) 
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat d p)ˣ →* H) (U D : Subgroup (Mat d p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-(g : Mat d p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat d p, ρ x = (p : ℤ_[p])^(2*d^2+12) • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat d p))
    (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    (E : T →+* Module.End K (Fin d → K))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap K (Module.End K (Fin d → K)) (algebraMap ℚ_[p] K z))
    (compat : ∀ X w, E (ι X) w = X.map j *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat d p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin d → K, x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : K, (g : Mat d p).map j *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin d → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (τ : G →* (Mat d p)ˣ) (Dg : ℕ → Subgroup G)
    (step : ∀ m, Dg (m+1) = (⁅Dg m,Dg m⁆ : Subgroup G).topologicalClosure)
    (lg : G → M) (clg : Continuous lg) (one : lg 1 = 0) (inv : ∀ x, lg x⁻¹ = -lg x)
    (base : Submodule.span ℤ_[p] (lg '' (Dg 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ m x y, lg x ∈ layer A ⊤ (m+1) → lg y ∈ layer A ⊤ (m+1) →
      ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (lg x) (lg y) ∧
        HasSum f (lg (x*y) - (lg x + lg y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (layer A ⊤ m) 0 (f i))
    (words : ∀ m, ∀ x ∈ Dg m, ∀ y ∈ Dg m, ∃ f : J → M,
      HasSum f (lg ⁅x,y⁆ - A (lg x) (lg y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (layer A ⊤ m) 0 (f j))
    (sm : ∀ g ∈ Dg h, ι (ρ (lg g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ Dg h, exp (ι (ρ (lg g))) = ι (τ g).val)
    (cong : ∀ g ∈ Dg h, ∃ X, (τ g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ Dg h, ∀ j, (p : ℤ_[p])^k ∣ ((τ g).val *ᵥ v - v) j) :
    k ≤ fastBound theory mb d * n * 2^h := by
  have det := no_line_detect mb rank ι cont inj small hn (2*d^2+12) A ρ rep v prim
    π U D sub dev red logs j hj E scalar compat forbid
  exact derived_growth theory rank A ρ faithful rep v hn det ι rowMap coord τ Dg step
    lg clg one inv base power prod words sm lift cong fixed
end Q473Plus.Lie.Grid.Model
