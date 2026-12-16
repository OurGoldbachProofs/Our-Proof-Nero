import Q473Plus.Cad.ExpOpen
import Q473Plus.Cad.ExpTangent

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem log_in_directions (hr : 0 < (expSeries ℚ_[p] A).radius) (S : Set A)
    (hc : IsClosed S) (hp : ∀ x ∈ S, ∀ n : ℕ, x ^ n ∈ S) :
    ∀ᶠ g in 𝓝 (1 : A), g ∈ S → matrixLog hr g ∈ expDirections ℚ_[p] S := by
  filter_upwards [exp_matrixLog hr, (matrixLog_tendsto hr).eventually
    (Metric.eball_mem_nhds (0 : A) hr)] with g he hb
  intro hg
  exact padic_exp_powers hb S hc fun n => by rw [he]; exact hp g hg n

theorem tangent_in_span (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (H : Subgroup G) (S : Set A) (hs : ∀ g ∈ H, (ρ g : A) ∈ S)
    (hl : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → matrixLog hr g ∈ expDirections ℚ_[p] S) :
    curveSpace ℚ_[p] ρ H ≤ Submodule.span ℚ_[p] (expDirections ℚ_[p] S) := by
  rintro X ⟨f, hf, _, hm, hd⟩
  have ht : Tendsto (fun t => (ρ (f t) : A)) (𝓝 0) (𝓝 1) := by
    simpa [hf] using hd.continuousAt.tendsto
  have hd' : HasFDerivAt (matrixLog hr) (1 : A →L[ℚ_[p]] A) (ρ (f 0) : A) := by
    simpa [hf] using (matrixLog_strict hr).hasFDerivAt
  have hder : HasDerivAt (fun t => matrixLog hr (ρ (f t) : A)) X (0 : ℚ_[p]) := by
    simpa [Function.comp_def] using hd'.comp_hasDerivAt 0 hd
  let M := Submodule.span ℚ_[p] (expDirections ℚ_[p] S)
  have hmem : ∀ᶠ t in 𝓝 0, matrixLog hr (ρ (f t) : A) ∈ M := by
    filter_upwards [hm, ht.eventually hl] with t h h'
    exact Submodule.subset_span (h' (hs _ h))
  apply M.isClosed_of_finiteDimensional.mem_of_tendsto hder.tendsto_slope_zero
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with t h
  exact M.smul_mem _ (M.sub_mem (by simpa using h) hmem.self_of_nhds)

end Q473Plus.Cad
