import Q473Plus.Exact.ProductWords
namespace Q473Plus.Lie
open Q473Plus.Exact
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime]
    {V G I J : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem derived_span
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (fg : L.FG)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (log : G → V) (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (H : ℕ → Subgroup G)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup G).topologicalClosure)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = L)
    (prod : ∀ n x y, log x ∈ layer b L (n+1) → log y ∈ layer b L (n+1) →
      ∃ (t : V) (f : I → V), (2 : ℤ_[p]) • t = b (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
          ∀ i, higherWord b p (layer b L n) 0 (f i))
    (comm : ∀ n, ∀ x ∈ H n, ∀ y ∈ H n, ∃ f : J → V,
      HasSum f (log ⁅x,y⁆ - b (log x) (log y)) ∧ ∀ j, higherWord b p (layer b L n) 0 (f j))
    (n : ℕ) : Submodule.span ℤ_[p] (log '' (H n : Set G)) = layer b L n := by
  have pow (m : ℕ) : ∀ x ∈ layer b L m, ∀ y ∈ layer b L m,
      b x y ∈ scaled (p : ℤ_[p]) 12 (layer b L m) := by
    induction m with
    | zero => exact power
    | succ m ih => exact derived_power b (layer b L m) _ jac ih
  have finite (m : ℕ) : (layer b L m).FG := by
    induction m with
    | zero => exact fg
    | succ m ih =>
      have hh := Submodule.FG.map₂ b ih ih
      rw [Submodule.map₂_eq_span_image2] at hh
      exact hh
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [step]
    refine padicDerivedFromWords b (layer b L n) jac (pow n) log (H n) (finite n) ih cont one inv
      ?_ (comm n)
    intro x y hx hy
    obtain ⟨t,f,half,sum,words⟩ := prod n x y hx hy
    exact productWords b (layer b L n) (finite n) jac (pow n) _ _ _ t hx hy half f sum words
end Q473Plus.Lie
