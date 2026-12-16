import Q473Plus.Exact.DerivedDefect
import Q473Plus.Exact.RationalBCH
import Q473Plus.Exact.AnalyticLog
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem tower_perfect (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (formula : formalDynkin hr B) (a : G →* A) (ca : Continuous a)
    (D : ℕ → Subgroup G) (closed : ∀ n, IsClosed (D n : Set G))
    (step : ∀ n, D (n+1) ≤ (⁅D n,D n⁆ : Subgroup G).topologicalClosure)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ D n, a g ∈ U)
    (S : Submodule ℚ_[p] A) (lie : ∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S)
    (span : ∀ᶠ n in atTop, Submodule.span ℚ_[p] ((matrixLog hr ∘ a) '' (D n : Set G)) = S) :
    S ≤ commSpace S := by
  obtain ⟨U,hu,bch⟩ := rational_bch hr B br formula S lie
  have c : ∀ᶠ x in 𝓝 (1 : A), ContinuousAt (matrixLog hr) x :=
    (analyticMatrixLog hr).eventually_analyticAt.mono (fun _ h => h.continuousAt)
  have near := c.and ((exp_matrixLog hr).and
    (show ∀ᶠ x in 𝓝 (1 : A), matrixLog hr x ∈ U from matrixLog_tendsto hr hu))
  obtain ⟨k,hk⟩ := eventually_atTop.mp span
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop k).and (shrink _ near)).exists
  have mem (g) (hg : g ∈ D n) : matrixLog hr (a g) ∈ S := by
    rw [← hk n hn]
    exact Submodule.subset_span ⟨g,hg,rfl⟩
  have d : Submodule.span ℚ_[p] ((matrixLog hr ∘ a) ''
      ((⁅D n,D n⁆ : Subgroup G).topologicalClosure : Set G)) ≤ commSpace S := by
    apply derived_defect _ _ _ (by simp) (closed n) _ (commSpace S).isClosed_of_finiteDimensional
    · intro g hg h hh
      have e := bch _ (hs g hg).2.2 _ (hs h hh).2.2 (mem g hg) (mem h hh)
      rw [(hs g hg).2.1,(hs h hh).2.1,← map_mul] at e
      exact e
    · intro g hg
      exact ((hs g hg).1.comp ca.continuousAt).continuousWithinAt
  exact (hk (n+1) (by omega)).ge.trans ((Submodule.span_mono (Set.image_mono (step n))).trans d)
end Q473Plus.Exact
