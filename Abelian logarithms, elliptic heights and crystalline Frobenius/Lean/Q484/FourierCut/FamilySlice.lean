import Q484.Tubes.RealSlice

namespace Q484.FourierCut
open Q484.Tubes MeasureTheory Metric Filter Topology
open scoped ENNReal

set_option maxHeartbeats 1000000 in
theorem family_slice_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (f : ℝ → (Fin d → ℝ) → ℝ)
    (hf : ∀ t, Measurable (f t)) (t₀ : ℝ)
    (y : Fin d → ℝ) (e : (Fin d → ℝ) ≃L[ℝ] X × ℝ)
    (h : (ℝ × X) × ℂ → ℂ) {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ p in 𝓝 (t₀,e y), b * ‖h ((p.1,p.2.1),(p.2.2 : ℂ))‖ ≤ f p.1 (e.symm p.2))
    (ha : ∀ᶠ p in 𝓝 ((t₀,(e y).1), ((e y).2 : ℂ)), ContinuousAt h p ∧
      AnalyticAt ℂ (fun z => h (p.1,z)) p.2)
    (hn : ¬ (fun z => h ((t₀,(e y).1),z)) =ᶠ[𝓝 ((e y).2 : ℂ)] 0) :
    ∃ U ∈ 𝓝 t₀, ∃ V ∈ 𝓝 y, ∃ (C unit : ℝ) (ord : ℕ), ∀ t ∈ U,
      ∃ chart : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X (f t),
        V ⊆ chart.domain ∧ chart.cost ≤ C ∧ chart.unit = unit ∧ chart.order = ord := by
  let proj := fun p : (ℝ × X) × ℂ => (p.1.1,p.1.2,p.2.re)
  let T := proj ⁻¹' {p : ℝ × X × ℝ |
    b * ‖h ((p.1,p.2.1),(p.2.2 : ℂ))‖ ≤ f p.1 (e.symm p.2)}
  have hproj : Continuous proj := by unfold proj; fun_prop
  have ht : T ∈ 𝓝 ((t₀,(e y).1), ((e y).2 : ℂ)) := by
    have hp : Tendsto proj (𝓝 ((t₀,(e y).1), ((e y).2 : ℂ))) (𝓝 (t₀,e y)) :=
      hproj.continuousAt
    exact hp.eventually hl
  obtain ⟨P,r,δ,M,_,hiP,hr,hδ,_,hsub,hfib⟩ :=
    exists_collar (f := h) (x := (t₀,(e y).1)) (c := ((e y).2 : ℂ)) (T := T) ht ha hn
  obtain ⟨q,hq,hqP⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hiP)
  let K := closedBall (e y).1 q
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi : (e y).1 ∈ interior K := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hq)
  obtain ⟨u,a,hu,hpos,hprep⟩ := disk_preparation hr hδ M
  let S := K ×ˢ closedBall (e y).2 r
  have hs : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have he : e y ∈ interior S := by
    unfold S
    rw [interior_prod_eq, interior_closedBall _ hr.ne']
    exact ⟨hi, mem_ball_self hr⟩
  obtain ⟨C,hC,hd⟩ := real_linear_compare ν e (e ⁻¹' S) K hK.measurableSet
    (fun _ hz => hz.1)
  have hmass : (ν.restrict K) Set.univ ≤ ENNReal.ofReal (ν K).toReal := by
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  refine ⟨ball t₀ q, ball_mem_nhds _ hq, e ⁻¹' S, e.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp he), C * ((u : ℝ) * 2 * (ν K).toReal), b*a, u, ?_⟩
  intro t ht
  have hxK (x : X) (hx : x ∈ K) : (t,x) ∈ P := by
    apply hqP
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_ball.mp ht).le (mem_closedBall.mp hx)
  refine ⟨⟨e ⁻¹' S, e, e.continuous.measurable, ν.restrict K, _, ENNReal.toReal_nonneg,
    hmass, C, hC, hd, u, hu, b*a, mul_pos hb hpos, S, hs.measurableSet, fun _ hz => hz,
    f t ∘ e.symm, (hf t).comp e.symm.continuous.measurable, fun z _ => by simp, ?_⟩, Set.Subset.rfl, le_rfl, rfl, rfl⟩
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨h₁,h₂,h₃⟩ := hfib (t,x) (hxK x hx)
      obtain ⟨roots,hroots⟩ := hprep _ _ h₁ h₂ h₃
      refine ⟨roots,?_⟩
      intro z hz
      have hz' : (z : ℂ) ∈ closedBall ((e y).2 : ℂ) r := by
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          ← dist_eq_norm]
        exact mem_closedBall.mp hz.2
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hroots (z : ℂ) hz') hb.le).trans ?_
      exact hsub (show ((t,x),(z : ℂ)) ∈ P ×ˢ closedBall ((e y).2 : ℂ) (4*r) from
        ⟨hxK x hx, closedBall_subset_closedBall (by linarith : r ≤ 4*r) hz'⟩)
    · exact ⟨fun _ => 0, fun _ hz => (hx hz.1).elim⟩

end Q484.FourierCut
