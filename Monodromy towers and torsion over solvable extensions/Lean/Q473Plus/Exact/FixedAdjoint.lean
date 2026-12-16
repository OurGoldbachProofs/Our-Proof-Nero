import Q473Plus.Exact.SmallAdjoint
import Q473Plus.Exact.DeepRecursion
namespace Q473Plus.Exact
open NormedSpace Module Filter Topology Q473Plus.Lie Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A G : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]

theorem fixed_adjoint_power (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (k : ℕ)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x) :
    let X := matrixLog hr ∘ a
    let M := fun n => Submodule.span ℤ_[p] (X '' (towerGroup G n : Set G))
    ∀ᶠ j in atTop, ∀ n ≥ j, ∀ x ∈ M j, ∀ y ∈ M n, B x y ∈ scaled (p : ℤ_[p]) k (M n) := by
  intro X M
  have near := (exp_matrixLog hr).and ((matrixLog_tendsto hr).eventually
    ((small_adjoint (p := p) a k).and (Metric.eball_mem_nhds (0 : A) hr)))
  filter_upwards [shrink _ near] with j hj
  intro n hnj
  have dec : towerGroup G n ≤ towerGroup G j :=
    Subgroup.topologicalClosure_mono (Subgroup.derivedSeries_antitone G hnj)
  have hn := fun g (hg : g ∈ towerGroup G n) => hj g (dec hg)
  have normal : (towerGroup G n).Normal := Subgroup.is_normal_topologicalClosure _
  have stable (u : G) (y : A) (hy : y ∈ M n) : a u * y * a u⁻¹ ∈ M n := by
    unfold M at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,hg,rfl⟩ := hy
      have hc := normal.conj_mem g hg u
      have eq : a u * exp (X g) = exp (X (u*g*u⁻¹)) * a u := by
        change a u * exp (matrixLog hr (a g)) = exp (matrixLog hr (a (u*g*u⁻¹))) * a u
        rw [(hn g hg).1,(hn _ hc).1,← map_mul,← map_mul,inv_mul_cancel_right]
      change a u * matrixLog hr (a g) * a u⁻¹ ∈ M n
      rw [log_intertwine (hn g hg).2.2 (hn _ hc).2.2 eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      exact Submodule.subset_span ⟨_,hc,rfl⟩
    | zero => simp
    | add x y _ _ h1 h2 => rw [mul_add,add_mul];exact (M n).add_mem h1 h2
    | smul c x _ h =>
      rw [← IsScalarTower.algebraMap_smul ℚ_[p] c x,mul_smul_comm,smul_mul_assoc,
        IsScalarTower.algebraMap_smul]
      exact (M n).smul_mem c h
  intro x hx y hy
  have sub : M j ≤ (scaled (p : ℤ_[p]) k (M n)).comap (B.flip y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change B (X g) y ∈ scaled (p : ℤ_[p]) k (M n)
    rw [br]
    exact (hj g hg).2.1 (hj g hg).2.2 ⟨g,(hj g hg).1⟩ _ stable y hy
  exact sub hx
end Q473Plus.Exact
