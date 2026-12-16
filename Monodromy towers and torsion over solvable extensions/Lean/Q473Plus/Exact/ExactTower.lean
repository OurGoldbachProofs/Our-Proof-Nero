import Q473Plus.Exact.AdjointPower
namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A G : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Module.IsTorsionFree ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [NonarchimedeanAddGroup A]

theorem exact_tower (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (ca : Continuous a)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (ref : FreeLieReferences p) :
    let M := fun n => Submodule.span ℤ_[p] ((matrixLog hr ∘ a) '' (towerGroup G n : Set G))
    ∀ᶠ n in atTop, M (n+1) = bracketSpan B (M n) := by
  filter_upwards [adjoint_power hr a 12 shrink B br,deep_recursion hr a ca shrink B br ref]
    with n power step
  exact step power
end Q473Plus.Exact
