import Mathlib

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- Linear changes of real period coordinates need no Jacobian hypothesis. -/
theorem linear_compare {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]
    (e : (Fin d → ℝ) ≃L[ℝ] X × ℂ)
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
  let T := K ×ˢ (Set.univ : Set ℂ)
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

end Q484.Tubes


