import Q473Plus.Lie.SpanGrowth
import Q473Plus.Lie.DerivedSpan
import Q473Plus.Lie.ComparisonGroup
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace
variable {p d : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem derived_growth [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (faithful : Function.Injective ρ)
    (comm : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) {a n h k : ℕ} (hn : 2 ≤ n)
    (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2),
      (p : ℤ_[p])^(a*(n+(2*d^2+12))) ∣ (ρ y *ᵥ v) j)
    {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (rowMap : Fin d → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* (Mat d p)ˣ) (H : ℕ → Subgroup G)
    (step : ∀ m, H (m+1) = (⁅H m,H m⁆ : Subgroup G).topologicalClosure)
    (log : G → M) (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ m x y, log x ∈ layer A ⊤ (m+1) → log y ∈ layer A ⊤ (m+1) →
      ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (layer A ⊤ m) 0 (f i))
    (words : ∀ m, ∀ x ∈ H m, ∀ y ∈ H m, ∃ f : J → M,
      HasSum f (log ⁅x,y⁆ - A (log x) (log y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (layer A ⊤ m) 0 (f j))
    (small : ∀ g ∈ H h, ι (ρ (log g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ H h, exp (ι (ρ (log g))) = ι (π g).val)
    (cong : ∀ g ∈ H h, ∃ X, (π g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ H h, ∀ j, (p : ℤ_[p])^k ∣ ((π g).val *ᵥ v - v) j) :
    k ≤ fastConstant theory d a * n * 2^h := by
  have jac (x y z) : A x (A y z) = A (A x y) z + A y (A x z) := by
    apply faithful
    simp only [map_add,comm]
    noncomm_ring
  have eq := derived_span A ⊤ (Module.Finite.fg_top) jac (fun x _ y _ => power x y)
    log cont one inv H step base prod words h
  exact span_growth theory rank A ρ faithful comm v hn det ι rowMap coord π (H h) log
    eq.ge small lift cong fixed
end Q473Plus.Lie.Grid.Model
