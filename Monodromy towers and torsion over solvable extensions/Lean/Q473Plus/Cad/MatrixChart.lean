import Q473Plus.Cad.ExpSpan
import Q473Plus.Cad.LogChart

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem lift_small {k : Type*} [NontriviallyNormedField k]
    [NormedAlgebra k A] (M : Submodule k A) (P : A → Prop)
    (hp : ∀ᶠ y in 𝓝 (0 : M), P y.val) :
    ∀ᶠ y in 𝓝 (0 : A), y ∈ M → P y := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Metric.ball_mem_nhds (0 : A) hr] with y hy
  intro h
  exact hb (show (⟨y,h⟩ : M) ∈ Metric.ball 0 r from hy)

theorem image_small (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G) (hc : IsCompact (H : Set G)) :
    ∀ᶠ y in 𝓝 (0 : A), y ∈ curveSpace ℚ_[p] ρ H →
      exp y ∈ (fun g => (ρ g : A)) '' (H : Set G) := by
  let S := (fun g => (ρ g : A)) '' (H : Set G)
  have hone : (1 : A) ∈ S := ⟨1, H.one_mem, by simp⟩
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, H.mul_mem hx hy, by simp⟩
  have hp : ∀ x ∈ S, ∀ n : ℕ, x ^ n ∈ S := by
    rintro _ ⟨x, hx, rfl⟩ n
    exact ⟨x ^ n, H.pow_mem hx n, by simp⟩
  have hl := log_in_directions hr S (hc.image he.continuous).isClosed hp
  have hle := tangent_in_span hr ρ H S (fun g hg => ⟨g, hg, rfl⟩) hl
  have hu := lift_small (Submodule.span ℚ_[p] (expDirections ℚ_[p] S))
    (fun y => exp y ∈ S) (exp_image_open hr S hone hmul hl)
  exact hu.mono fun _ h hx => h (hle hx)

theorem matrix_chart (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (H : Subgroup G) (hc : IsCompact (H : Set G)) :
    logChartAtOne ℚ_[p] ρ (fun g => matrixLog hr (ρ g : A)) H := by
  have ht : Tendsto (fun g => (ρ g : A)) (𝓝 1) (𝓝 1) := by
    simpa using he.continuous.tendsto 1
  filter_upwards [small_logs_tangent hr ρ he H hc, ht.eventually (exp_matrixLog hr),
    ((matrixLog_tendsto hr).comp ht).eventually (image_small hr ρ he H hc)] with g hg hlog hsmall
  refine ⟨hg, fun hx => ?_⟩
  have hm := hsmall hx
  change exp (matrixLog hr (ρ g : A)) ∈ (fun a => (ρ a : A)) '' (H : Set G) at hm
  rw [hlog] at hm
  obtain ⟨a, ha, h⟩ := hm
  exact he.injective h ▸ ha

end Q473Plus.Cad
