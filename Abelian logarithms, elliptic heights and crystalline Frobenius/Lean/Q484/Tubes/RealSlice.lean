import Q484.Tubes.RealAtlas
import Q484.Tubes.Collar
import Q484.Tubes.Disk

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- Linear changes of real period coordinates need no Jacobian hypothesis. -/
theorem real_linear_compare {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]
    (e : (Fin d → ℝ) ≃L[ℝ] X × ℝ)
    (D : Set (Fin d → ℝ)) (K : Set X) (hK : MeasurableSet K)
    (sub : ∀ y ∈ D, (e y).1 ∈ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict D).map e ≤
        ENNReal.ofReal C • ((ν.restrict K).prod volume) := by
  let μ := Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
  let a := Measure.addHaarScalarFactor (μ.map e) (ν.prod volume)
  have hmap : μ.map e = a • (ν.prod volume) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨a, a.coe_nonneg, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  apply Measure.le_iff.mpr
  intro s hs
  let T := K ×ˢ (Set.univ : Set ℝ)
  have ht : MeasurableSet T := hK.prod MeasurableSet.univ
  have he := e.continuous.measurable
  rw [Measure.map_apply he hs, Measure.restrict_apply (he hs)]
  have hd : e ⁻¹' s ∩ D ⊆ e ⁻¹' (s ∩ T) :=
    fun y hy => ⟨hy.1, sub y hy.2, Set.mem_univ _⟩
  refine (measure_mono hd).trans ?_
  change μ (e ⁻¹' (s ∩ T)) ≤ _
  rw [← Measure.map_apply he (hs.inter ht), hmap, smul_apply, smul_apply,
    ← Measure.restrict_apply hs]
  unfold T
  rw [Measure.restrict_prod_eq_prod_univ]
  exact le_rfl

open Metric Filter Topology

theorem real_slice_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (y : Fin d → ℝ) (e : (Fin d → ℝ) ≃L[ℝ] X × ℝ)
    (h : X × ℂ → ℂ) {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ p in 𝓝 (e y), b * ‖h (p.1,(p.2 : ℂ))‖ ≤ f (e.symm p))
    (ha : ∀ᶠ p in 𝓝 ((e y).1, ((e y).2 : ℂ)), ContinuousAt h p ∧ AnalyticAt ℂ (fun z => h (p.1,z)) p.2)
    (hn : ¬ (fun z => h ((e y).1,z)) =ᶠ[𝓝 ((e y).2 : ℂ)] 0) :
    ∃ chart : RealBox (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior chart.domain := by
  let proj := fun p : X × ℂ => (p.1,p.2.re)
  let T := proj ⁻¹' {p : X × ℝ | b * ‖h (p.1,(p.2 : ℂ))‖ ≤ f (e.symm p)}
  have hproj : Continuous proj := continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)
  have ht : T ∈ 𝓝 ((e y).1, ((e y).2 : ℂ)) := by
    have hp : Tendsto proj (𝓝 ((e y).1, ((e y).2 : ℂ))) (𝓝 (e y)) :=
      hproj.continuousAt
    exact hp.eventually hl
  obtain ⟨K,r,δ,M,hK,hi,hr,hδ,_,hsub,hfib⟩ :=
    exists_collar (f := h) (x := (e y).1) (c := ((e y).2 : ℂ)) (T := T) ht ha hn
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
  refine ⟨⟨e ⁻¹' S, e, e.continuous.measurable, ν.restrict K, _, ENNReal.toReal_nonneg,
    hmass, C, hC, hd, u, hu, b*a, mul_pos hb hpos, S, hs.measurableSet, fun _ hz => hz,
    f ∘ e.symm, hf.comp e.symm.continuous.measurable, fun z _ => by simp, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨h₁,h₂,h₃⟩ := hfib x hx
      obtain ⟨roots,hroots⟩ := hprep _ _ h₁ h₂ h₃
      refine ⟨roots,?_⟩
      intro z hz
      have hz' : (z : ℂ) ∈ closedBall ((e y).2 : ℂ) r := by
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          ← dist_eq_norm]
        exact mem_closedBall.mp hz.2
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hroots (z : ℂ) hz') hb.le).trans ?_
      exact hsub (show (x,(z : ℂ)) ∈ K ×ˢ closedBall ((e y).2 : ℂ) (4*r) from
        ⟨hx, closedBall_subset_closedBall (by linarith : r ≤ 4*r) hz'⟩)
    · exact ⟨fun _ => 0, fun _ hz => (hx hz.1).elim⟩
  · exact interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage e.continuous) (show y ∈ e ⁻¹' interior S from he)

end Q484.Tubes

