import Q484.Tubes.Linear
import Q484.Tubes.Atlas
import Q484.Tubes.Collar
import Q484.Tubes.Disk
open MeasureTheory Metric Filter Topology

namespace Q484.Tubes

theorem slice_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (y : Fin d → ℝ) (e : (Fin d → ℝ) ≃L[ℝ] X × ℂ)
    (h : X × ℂ → ℂ) {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ p in 𝓝 (e y), b * ‖h p‖ ≤ f (e.symm p))
    (ha : ∀ᶠ p in 𝓝 (e y), ContinuousAt h p ∧ AnalyticAt ℂ (fun z => h (p.1,z)) p.2)
    (hn : ¬ (fun z => h ((e y).1,z)) =ᶠ[𝓝 (e y).2] 0) :
    ∃ chart : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain := by
  let T := {p | b * ‖h p‖ ≤ f (e.symm p)}
  obtain ⟨K,r,δ,M,hK,hi,hr,hδ,_,hsub,hfib⟩ :=
    exists_collar (f := h) (x := (e y).1) (c := (e y).2) (T := T) hl ha hn
  obtain ⟨u,a,hu,hpos,hprep⟩ := disk_preparation hr hδ M
  let S := K ×ˢ closedBall (e y).2 r
  have hs : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have he : e y ∈ interior S := by
    unfold S
    rw [interior_prod_eq, interior_closedBall _ hr.ne']
    exact ⟨hi, mem_ball_self hr⟩
  obtain ⟨C,hC,hd⟩ := linear_compare ν e (e ⁻¹' S) K hK.measurableSet
    (fun _ hz => hz.1)
  have hmass : (ν.restrict K) Set.univ ≤ ENNReal.ofReal (ν K).toReal := by
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  refine ⟨⟨e ⁻¹' S, e, e.continuous.measurable, ν.restrict K, _, ENNReal.toReal_nonneg,
    hmass, C, hC, hd, u, hu, b*a, mul_pos hb hpos, S, hs.measurableSet, fun _ hz => hz,
    f ∘ e.symm, hf.comp e.symm.continuous.measurable, fun z _ => by simp, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨h₁,h₂,h₃⟩ := hfib x hx
      obtain ⟨roots,hroots⟩ := hprep _ _ h₁ h₂ h₃
      refine ⟨roots,?_⟩
      intro z hz
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hroots z hz.2) hb.le).trans ?_
      exact hsub (show (x,z) ∈ K ×ˢ closedBall (e y).2 (4*r) from
        ⟨hx, closedBall_subset_closedBall (by linarith : r ≤ 4*r) hz.2⟩)
    · exact ⟨fun _ => 0, fun _ hz => (hx hz.1).elim⟩
  · exact interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage e.continuous) (show y ∈ e ⁻¹' interior S from he)

end Q484.Tubes
