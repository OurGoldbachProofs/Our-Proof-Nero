import Q473Plus.Lie.NearbyForbid
import Q473Plus.Lie.FastFromLogs
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
theorem primary_from_logs {p genus d₀ : ℕ} [Fact p.Prime] {T M H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem) (rank : Module.finrank ℤ_[p] M ≤ (2*genus)^2)
    (ι : Mat (2*genus) p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat (2*genus) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat (2*genus) p)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat (2*genus) p)ˣ →* H) (U D : Subgroup (Mat (2*genus) p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-(g : Mat (2*genus) p) =
      (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat (2*genus) p, ρ x = (p : ℤ_[p])^(2*(2*genus)^2+12) • X ∧
      (∃ a : Mat (2*genus) p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat (2*genus) p))

    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (S : Set (Mat (2*genus) p))
    (red' : ∀ u v : (Mat (2*genus) p)ˣ, π u = π v → ∀ i k, (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) ∣ u.val i k - v.val i k)
    (sand : ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich S U (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O S (Nat.log p D₀)))
    {h k : ℕ} (rowMap : Fin (2*genus) → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (τ : G →* (Mat (2*genus) p)ˣ) (Dg : ℕ → Subgroup G)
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
    k ≤ primaryExponent theory mb C D₀ genus d₀ h p := by
  have hn := primaryDepth_spec C D₀ genus d₀ p
  have forbid := Nearby.nearby_forbid π U D S _ _ _ hn.2 red' sand integers frame
  exact fast_from_logs theory mb rank ι cont inj small hn.1 A ρ faithful rep v prim
    π U D sub dev red logs _ ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp
      (IsFractionRing.injective ℤ_[p] ℚ_[p])) E scalar compat forbid rowMap coord τ Dg step
    lg clg one inv base power prod words sm lift cong fixed
end Q473Plus.Lie.Grid.Model

