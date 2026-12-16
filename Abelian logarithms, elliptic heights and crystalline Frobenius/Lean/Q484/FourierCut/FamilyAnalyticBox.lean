import Q484.FourierCut.FamilyDirection
import Q484.FourierCut.FamilySlice

namespace Q484.FourierCut
open Q484.Tubes MeasureTheory Filter Topology

theorem family_analytic_box {g : ℕ}
    (f : ℝ → (Fin (g+1) → ℝ) → ℝ) (hf : ∀ t, Measurable (f t))
    (t₀ : ℝ) (y : Fin (g+1) → ℝ) (h : ℝ × (Fin (g+1) → ℂ) → ℂ)
    (ha : ∀ᶠ p in 𝓝 (t₀,complexify y), ContinuousAt h p ∧
      AnalyticAt ℂ (fun z => h (p.1,z)) p.2)
    (hn : ¬ f t₀ =ᶠ[𝓝 y] 0)
    (w : ℝ × (Fin (g+1) → ℝ) → ℝ) (hw : ContinuousAt w (t₀,y))
    (hp : 0 < w (t₀,y))
    (he : ∀ᶠ p in 𝓝 (t₀,y), f p.1 p.2 = w p * ‖h (p.1,complexify p.2)‖) :
    ∃ U ∈ 𝓝 t₀, ∃ V ∈ 𝓝 y, ∃ (C unit : ℝ) (ord : ℕ), ∀ t ∈ U,
      ∃ chart : RealBox (Measure.pi (fun _ : Fin (g+1) => (volume : Measure ℝ)))
          (Fin g → ℝ) (f t),
        V ⊆ chart.domain ∧ chart.cost ≤ C ∧ chart.unit = unit ∧ chart.order = ord := by
  have hne : ¬ (fun z => h (t₀,complexify z)) =ᶠ[𝓝 y] 0 := by
    intro hz
    apply hn
    have ht : Tendsto (fun z => (t₀,z)) (𝓝 y) (𝓝 (t₀,y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually he,hz] with z hze hz'
    change h (t₀,complexify z) = 0 at hz'
    change f t₀ z = w (t₀,z) * ‖h (t₀,complexify z)‖ at hze
    simp [hze,hz']
  obtain ⟨e,H,heq,ha',hn'⟩ := family_direction t₀ y h ha hne
  refine family_slice_box volume f hf t₀ y e H (half_pos hp) ?_ ha' hn'
  have hsmall := hw.eventually (lt_mem_nhds (half_lt_self hp))
  have ht : Tendsto (fun p : ℝ × (Fin g → ℝ) × ℝ => (p.1,e.symm p.2))
      (𝓝 (t₀,e y)) (𝓝 (t₀,y)) := by
    have hc : Continuous (fun p : ℝ × (Fin g → ℝ) × ℝ => (p.1,e.symm p.2)) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    simpa only [e.symm_apply_apply] using hc.tendsto (t₀,e y)
  filter_upwards [ht.eventually (he.and hsmall)] with p hpp
  have hp' : f p.1 (e.symm p.2) =
      w (p.1,e.symm p.2) * ‖h (p.1,complexify (e.symm p.2))‖ := hpp.1
  rw [heq p.1 p.2, hp']
  exact mul_le_mul_of_nonneg_right (le_of_lt hpp.2) (norm_nonneg _)

end Q484.FourierCut
