import Q473Plus.Exact.LogRadical
import Q473Plus.Exact.TowerPerfect
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p : ℕ} [Fact p.Prime] {A V G J : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A] [Algebra ℚ A]
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Group G]

theorem tower_radical (hr : 0 < (expSeries ℚ_[p] A).radius)
    (E : A →ₐ[ℚ_[p]] Module.End ℚ_[p] V) (ρ : G →* A)
    (D : ℕ → Subgroup G) (normal : ∀ n, (D n).Normal)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ D n, ρ g ∈ U)
    (W : J → Submodule ℚ_[p] V) (dec : ⨆ j, W j = ⊤)
    (simple : ∀ j, simpleUnder (E.toMonoidHom.comp ρ) ⊤ (W j))
    (S : Submodule ℚ_[p] A) (perfect : S ≤ commSpace S)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p] ((matrixLog hr ∘ ρ) '' (D n : Set G)) = S) :
    ∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] V),
      T.toSubmodule = S.map E.toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T := by
  have near := ((matrixLog_tendsto hr).eventually
    (show ∀ᶠ x in 𝓝 (0 : A), x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius from
      Metric.eball_mem_nhds _ hr)).and (exp_matrixLog hr)
  obtain ⟨n,he,hn⟩ := (span.and (shrink _ near)).exists
  letI := normal n
  rw [Set.image_eq_range] at he
  let X := fun g : D n => matrixLog hr (ρ g.val)
  change Submodule.span ℚ_[p] (Set.range X) = S at he
  obtain ⟨T,ht,rad⟩ := logRadical E ρ (D n) X (fun g => (hn _ g.property).1)
    (fun g => (hn _ g.property).2) W dec simple (by dsimp only; rw [he];exact perfect)
  refine ⟨T,?_,rad⟩
  rw [← he,Submodule.map_span,← Set.range_comp]
  exact ht
end Q473Plus.Exact
