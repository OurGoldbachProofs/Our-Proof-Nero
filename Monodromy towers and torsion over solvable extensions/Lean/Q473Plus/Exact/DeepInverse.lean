import Q473Plus.Exact.AnalyticLog
import Q473Plus.Exact.ClosedStep
namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Group G] [TopologicalSpace G]

theorem deep_inverse (hr : 0 < (expSeries ℚ_[p] A).radius)
    (a : G →* A) (ca : Continuous a) (D : ℕ → Subgroup G)
    (shrink : ∀ U ∈ 𝓝 (1 : A), ∀ᶠ n in atTop, ∀ g ∈ D n, a g ∈ U) :
    ∀ᶠ n in atTop, ContinuousOn (matrixLog hr ∘ a) (D n : Set G) ∧
      ∀ g ∈ D n, matrixLog hr (a g⁻¹) = -matrixLog hr (a g) := by
  have c : ∀ᶠ x in 𝓝 (1 : A), ContinuousAt (matrixLog hr) x :=
    (analyticMatrixLog hr).eventually_analyticAt.mono (fun _ h => h.continuousAt)
  have neg : Tendsto (fun x => -matrixLog hr x) (𝓝 (1 : A)) (𝓝 0) := by
    simpa using (matrixLog_tendsto hr).neg
  have small := Metric.eball_mem_nhds (0 : A) hr
  have near := c.and ((exp_matrixLog hr).and (((matrixLog_tendsto hr).eventually small).and
    ((neg.eventually small).and (neg.eventually (matrixLog_exp hr)))))
  filter_upwards [shrink _ near] with n h
  refine ⟨fun g hg => ((h g hg).1.comp ca.continuousAt).continuousWithinAt,?_⟩
  intro g hg
  obtain ⟨_,he,hx,hy,hl⟩ := h g hg
  have e : a g * exp (-matrixLog hr (a g)) = 1 := by
    conv => lhs; lhs; rw [← he]
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right hx hy,
      add_neg_cancel,exp_zero]
  have eq : a g⁻¹ = exp (-matrixLog hr (a g)) := by
    calc
      a g⁻¹ = a g⁻¹ * (a g * exp (-matrixLog hr (a g))) := by rw [e,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [eq]
  exact hl
end Q473Plus.Exact
