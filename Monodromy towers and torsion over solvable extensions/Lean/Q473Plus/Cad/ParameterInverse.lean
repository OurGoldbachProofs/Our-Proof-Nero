import Q473Plus.Cad.ParameterGerm
import Q473Plus.Cad.ParameterOpen
import Q473Plus.Cad.LogAnalytic

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G E : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

theorem parameter_inverse (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (D : E →L[ℚ_[p]] A)
    (P : A →L[ℚ_[p]] E) (hd : ∀ x, D x ∈ curveSpace ℚ_[p] ρ ⊤)
    (hl : ∀ x, P (D x) = x)
    (hright : ∀ X ∈ curveSpace ℚ_[p] ρ ⊤, D (P X) = X) :
    ∃ (φ : E → G) (V : Set E), V ∈ 𝓝 0 ∧
      (∀ W ⊆ V, IsOpen W → IsOpen (φ '' W)) ∧
      ∀ z ∈ V, AnalyticAt ℚ_[p] (fun x => (ρ (φ x) : A)) z := by
  obtain ⟨φ, ht, ha⟩ := parameter_germ hr ρ he D hd
  let ψ := fun g => P (matrixLog hr (ρ g : A))
  have hD : Tendsto D (𝓝 0) (𝓝 0) := by simpa using D.continuous.tendsto 0
  have hρ : Tendsto (fun g => (ρ g : A)) (𝓝 1) (𝓝 1) := by
    simpa using he.continuous.tendsto 1
  have hψ : Tendsto ψ (𝓝 1) (𝓝 0) := by
    have hP : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    exact hP.comp ((matrixLog_tendsto hr).comp hρ)
  have hleft : ∀ᶠ x in 𝓝 0, ψ (φ x) = x := by
    filter_upwards [ha, hD.eventually (matrixLog_exp hr)] with x hx hlog
    unfold ψ
    rw [hx.1, hlog, hl]
  have hc : IsCompact ((⊤ : Subgroup G) : Set G) := isCompact_univ
  have hrev : ∀ᶠ g in 𝓝 1, φ (ψ g) = g ∧ ContinuousAt ψ g := by
    filter_upwards [hψ.eventually ha, hρ.eventually (exp_matrixLog hr),
      small_logs_tangent hr ρ he ⊤ hc,
      hρ.eventually (analytic_matrixLog hr).eventually_analyticAt] with g hg hlog hm hcont
    refine ⟨he.injective ?_, P.continuous.continuousAt.comp
      (hcont.continuousAt.comp (f := fun a => (ρ a : A)) he.continuous.continuousAt)⟩
    change (ρ (φ (ψ g)) : A) = (ρ g : A)
    rw [hg.1]
    unfold ψ
    rw [hright _ (hm (Subgroup.mem_top _)), hlog]
  obtain ⟨U, hu, ho⟩ := parameter_open 0 1 φ ψ ht hleft hrev
  exact ⟨φ, U ∩ {x | AnalyticAt ℚ_[p] (fun y => (ρ (φ y) : A)) x},
    inter_mem hu (ha.mono fun _ h => h.2), fun W h => ho W (h.trans Set.inter_subset_left),
    fun _ h => h.2⟩

end Q473Plus.Cad
