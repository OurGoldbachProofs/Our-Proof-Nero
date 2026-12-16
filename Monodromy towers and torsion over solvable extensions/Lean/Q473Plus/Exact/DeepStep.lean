import Q473Plus.Exact.DeepInverse
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Module ℤ_[p] A] [ContinuousSMul ℤ_[p] A]

noncomputable abbrev towerGroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) := (Subgroup.derivedSeries G n).topologicalClosure

theorem deep_step (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (ca : Continuous a)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (I : Ideal ℤ_[p]) (small : I ≤ Ring.jacobson ℤ_[p]) :
    let X := matrixLog hr ∘ a
    let M := fun n => Submodule.span ℤ_[p] (X '' (towerGroup G n : Set G))
    ∀ᶠ n in atTop, let D := bracketSpan B (M n)
      D.FG →
      (∀ x ∈ towerGroup G n, ∀ y ∈ towerGroup G n, X x ∈ D → X y ∈ D →
        X (x*y) - (X x + X y) ∈ D) →
      (∀ x ∈ towerGroup G n, ∀ y ∈ towerGroup G n, B (X x) (X y) - X ⁅x,y⁆ ∈ I • D) →
      M (n+1) = D := by
  intro X M
  filter_upwards [deep_inverse hr a ca (towerGroup G) shrink] with n hn
  intro D fg prod comm
  change Submodule.span ℤ_[p] (X '' ((Subgroup.derivedSeries G (n+1)).topologicalClosure : Set G)) = D
  rw [derived_closed_step]
  exact restrictedDerivedBracket B X (towerGroup G n) I small hn.1 isClosed_closure
    (by simp [X]) hn.2 D rfl (Submodule.isCompact_of_fg fg).isClosed fg prod comm
end Q473Plus.Exact
