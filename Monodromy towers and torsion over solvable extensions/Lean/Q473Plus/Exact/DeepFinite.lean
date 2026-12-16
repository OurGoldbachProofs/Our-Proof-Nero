import Q473Plus.Exact.DeepStep
import Q473Plus.Exact.StandardLattice
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [FiniteDimensional ℚ_[p] A]

theorem deep_finite (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (cb : Continuous fun z : A × A => B z.1 z.2) :
    ∀ᶠ n in atTop, (bracketSpan B (Submodule.span ℤ_[p]
      ((matrixLog hr ∘ a) '' (towerGroup G n : Set G)))).FG := by
  obtain ⟨L,fg,op⟩ := standardLattice (p := p) (A := A)
  have ct := cb.tendsto ((0 : A), (0 : A))
  simp only [map_zero,LinearMap.zero_apply,nhds_prod_eq] at ct
  obtain ⟨U,hu,V,hv,sub⟩ := Filter.mem_prod_iff.mp (ct op)
  filter_upwards [shrink _ (matrixLog_tendsto hr hu),shrink _ (matrixLog_tendsto hr hv)] with n u v
  apply fg.of_le
  apply bracketSpan_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact sub (show (matrixLog hr (a x),matrixLog hr (a y)) ∈ U ×ˢ V from ⟨u x hx,v y hy⟩)
end Q473Plus.Exact
