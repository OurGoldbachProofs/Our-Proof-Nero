import Q484.Tubes.ComplexUnique

open Filter Metric
open scoped Topology
namespace Q484.Tubes

theorem real_witness {d : ℕ} (P : (Fin d → ℂ) → Prop)
    (hloc : ∀ x, ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ↔ P y)
    (hne : ∃ x, P x) : ∃ x : Fin d → ℝ, P (fun i => (x i : ℂ)) := by
  let S := {a : Fin d → ℂ | ∀ᶠ y in 𝓝 a, ¬ P y}
  have hs : IsClosed S := by
    refine isClosed_iff_frequently.mpr ?_
    intro a ha
    obtain ⟨f,hf,he⟩ := hloc a
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
    have han : AnalyticOnNhd ℂ f (ball a r) := fun _ hy => (hball hy).1
    obtain ⟨b,hb,hbr⟩ := (ha.and_eventually (ball_mem_nhds a hr)).exists
    change ∀ᶠ y in 𝓝 b, ¬ P y at hb
    have hz : f =ᶠ[𝓝 b] (fun _ => (0 : ℂ)) := by
      filter_upwards [hb, isOpen_ball.mem_nhds hbr] with y hy hyr
      exact not_ne_iff.mp (mt (hball hyr).2.mp hy)
    have hzero := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball a r).isPreconnected hbr hz
    change ∀ᶠ y in 𝓝 a, ¬ P y
    filter_upwards [ball_mem_nhds a hr] with y hy
    exact fun h => (hball hy).2.mpr h (hzero hy)
  have hc : IsClopen S := ⟨hs, isOpen_setOfPred_eventually_nhds⟩
  by_contra! hall
  obtain ⟨f,hf,he⟩ := hloc 0
  have ht : Tendsto (fun x : Fin d → ℝ => fun i => (x i : ℂ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : Fin d → ℝ => fun i => (x i : ℂ)) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    have ht := h.tendsto 0
    have heq : (fun i : Fin d => (((0 : Fin d → ℝ) i : ℝ) : ℂ)) = 0 := by funext i; simp
    change Tendsto _ _ (𝓝 (fun i : Fin d => (((0 : Fin d → ℝ) i : ℝ) : ℂ))) at ht
    rw [heq] at ht
    exact ht
  have hz : f =ᶠ[𝓝 0] 0 := by
    apply complex_unique hf
    filter_upwards [ht.eventually he] with y hy
    exact not_ne_iff.mp (mt hy.mp (hall y))
  have h0 : (0 : Fin d → ℂ) ∈ S := by
    change ∀ᶠ y in 𝓝 (0 : Fin d → ℂ), ¬ P y
    filter_upwards [hz, he] with y hy h
    exact fun h' => h.mpr h' hy
  obtain ⟨b,hb⟩ := hne
  have hmem : b ∈ S := (hc.eq_univ ⟨0,h0⟩).symm ▸ Set.mem_univ b
  change ∀ᶠ y in 𝓝 b, ¬ P y at hmem
  exact hmem.self_of_nhds hb

end Q484.Tubes


