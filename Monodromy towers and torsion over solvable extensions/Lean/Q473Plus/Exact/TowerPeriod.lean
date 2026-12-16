import Q473Plus.Exact.SubspacePeriod
import Q473Plus.Exact.FixedAdjoint
import Q473Plus.Exact.ExactTower
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A W G : Type} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedRing W] [NormedAlgebra ℚ_[p] W] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    [ContinuousSMul ℤ_[p] W] [IsUltrametricDist W] [CompleteSpace W]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Module.IsTorsionFree ℤ_[p] W] [NonarchimedeanAddGroup W]
local notation "Idx" => SimpleIndex ℚ_[p] A

theorem tower_period (hr : 0 < (expSeries ℚ_[p] W).radius)
    (a : G →* W) (ca : Continuous a)
    (shrink : ∀ U ∈ 𝓝 (1 : W), ∀ᶠ n in atTop, ∀ g ∈ towerGroup G n, a g ∈ U)
    (C : W →ₗ[ℤ_[p]] W →ₗ[ℤ_[p]] W) (br : ∀ x y, C x y = x*y-y*x)
    (ref : FreeLieReferences p) (S : Submodule ℚ_[p] W)
    (E : A ≃ₗ[ℚ_[p]] S) (rep : ∀ x y, C (E x).val (E y).val = (E ⁅x,y⁆).val)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p]
      ((matrixLog hr ∘ a) '' (towerGroup G n : Set G)) = S) :
    ∃ (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] S),
      Finite (Set.range F) ∧
      (∀ᶠ n in atTop, Submodule.span ℤ_[p] ((matrixLog hr ∘ a) '' (towerGroup G n : Set G)) =
        ((F n).map (depthScale E (d n))).map (S.subtype.restrictScalars ℤ_[p])) ∧
      ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
        ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
          ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  refine subspace_period S E C rep (by simp only [br];fun_prop)
    (fun n => (matrixLog hr ∘ a) '' (towerGroup G n : Set G)) ?_ span ?_
    (exact_tower hr a ca shrink C br ref)
  · intro U hu
    filter_upwards [shrink _ (matrixLog_tendsto hr hu)] with n hn
    rintro _ ⟨g,hg,rfl⟩
    exact hn g hg
  · filter_upwards [fixed_adjoint_power hr a 0 shrink C br] with j hj
    intro n hn x hx y hy
    obtain ⟨z,hz,eq⟩ := hj n hn x hx y hy
    change (p : ℤ_[p])^0 • z = C x y at eq
    rw [pow_zero,one_smul] at eq
    exact eq ▸ hz
end Q473Plus.Exact
