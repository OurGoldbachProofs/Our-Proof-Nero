import Q473Plus.Cad.MatrixChart

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G E : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

theorem parameter_germ (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (D : E →L[ℚ_[p]] A)
    (hd : ∀ x, D x ∈ curveSpace ℚ_[p] ρ ⊤) :
    ∃ φ : E → G, Tendsto φ (𝓝 0) (𝓝 1) ∧
      ∀ᶠ t in 𝓝 0, (ρ (φ t) : A) = exp (D t) ∧
        AnalyticAt ℚ_[p] (fun x => (ρ (φ x) : A)) t := by
  classical
  let φ := fun t => Function.invFun (fun g => (ρ g : A)) (exp (D t))
  have hc : IsCompact ((⊤ : Subgroup G) : Set G) := isCompact_univ
  have ht : Tendsto D (𝓝 0) (𝓝 0) := by simpa using D.continuous.tendsto 0
  have heq : ∀ᶠ t in 𝓝 0, (ρ (φ t) : A) = exp (D t) := by
    filter_upwards [ht.eventually (image_small hr ρ he ⊤ hc)] with t h
    obtain ⟨g, _, hg⟩ := h (hd t)
    unfold φ
    rw [← hg, Function.leftInverse_invFun he.injective g]
  have ha : ∀ᶠ t in 𝓝 0, AnalyticAt ℚ_[p] (fun x => (ρ (φ x) : A)) t := by
    filter_upwards [ht.eventually (Metric.eball_mem_nhds (0 : A) hr),
      eventually_eventually_nhds.mpr heq] with t hb hh
    have h : AnalyticAt ℚ_[p] (fun x => exp (D x)) t :=
      AnalyticAt.comp (f := D) (analyticAt_exp_of_mem_ball (D t) hb) (D.analyticAt t)
    exact h.congr (Filter.EventuallyEq.symm hh)
  have h0 : φ 0 = 1 := he.injective (by simpa using heq.self_of_nhds)
  have hcont : ContinuousAt φ 0 := he.continuousAt_iff.mpr ha.self_of_nhds.continuousAt
  exact ⟨φ, by simpa [h0] using hcont.tendsto, heq.and ha⟩

end Q473Plus.Cad
