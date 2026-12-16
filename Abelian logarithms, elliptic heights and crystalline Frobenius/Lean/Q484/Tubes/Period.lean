import Q484.Tubes.Linear
import Q484.Tubes.Frame
import Q484.Tubes.Atlas
import Q484.Tubes.Regular

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- Either a regular point or an actual preparation in a linear coordinate
of the universal cover suffices. The compact base and its measure are
constructed by projection, without a change-of-variables input. -/
theorem period_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (y : Fin d → ℝ) (e : (Fin d → ℝ) ≃L[ℝ] X × ℂ)
    (T : Set (X × ℂ)) (hc : IsCompact T) (hy : e y ∈ interior T)
    (h : (ContinuousOn (f ∘ e.symm) T ∧ ∀ z ∈ T, 0 < f (e.symm z)) ∨
      ∃ (frame : X × ℂ → ℝ) (unit : X × ℂ → ℂ) (u : ℕ),
      ContinuousOn frame T ∧ ContinuousOn unit T ∧
      (∀ z ∈ T, 0 < frame z) ∧ (∀ z ∈ T, unit z ≠ 0) ∧ 0 < u ∧
      ∀ x : X, ∃ r : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ T →
        f (e.symm (x,z)) = frame (x,z) * ‖unit (x,z) * ∏ i, (z - r i)‖) :
    ∃ b : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) X f,
      y ∈ interior b.domain := by
  have hne : T.Nonempty := ⟨e y, interior_subset hy⟩
  have prep : ∃ (u : ℕ) (c : ℝ), 0 < u ∧ 0 < c ∧
      ∀ x : X, ∃ r : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ T →
      c * (∏ i, ‖z - r i‖) ≤ f (e.symm (x,z)) := by
    rcases h with ⟨hv,hp⟩ | ⟨frame,unit,u,hf',hu,hp,hn,hpos,hfac⟩
    · obtain ⟨c,hc',hr⟩ := regular_chart hc hne _ hv hp
      exact ⟨1,c,Nat.one_pos,hc',hr⟩
    · obtain ⟨c,hc',hl⟩ := frame_bound hc hne frame unit hf' hu hp hn
      refine ⟨u,c,hpos,hc',?_⟩
      intro x
      obtain ⟨r,hr⟩ := hfac x
      refine ⟨r, fun z hz => ?_⟩
      rw [hr z hz]
      exact hl (x,z) hz u z r
  obtain ⟨u,c,hu,hc',hr⟩ := prep
  let K := Prod.fst '' T
  have hk : IsCompact K := hc.image continuous_fst
  obtain ⟨C,hC,hd⟩ := linear_compare ν e (e ⁻¹' T) K hk.measurableSet
    (fun z hz => ⟨e z,hz,rfl⟩)
  have hmass : (ν.restrict K) Set.univ ≤ ENNReal.ofReal (ν K).toReal := by
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hk.measure_lt_top.ne]
  refine ⟨⟨e ⁻¹' T, e, e.continuous.measurable, ν.restrict K, _, ENNReal.toReal_nonneg,
    hmass, C, hC, hd, u, hu, c, hc', T, hc.measurableSet, fun _ hz => hz,
    f ∘ e.symm, hf.comp e.symm.continuous.measurable, fun z _ => by simp, hr⟩, ?_⟩
  exact interior_maximal (Set.preimage_mono interior_subset)
    (isOpen_interior.preimage e.continuous) (show y ∈ e ⁻¹' interior T from hy)

end Q484.Tubes
