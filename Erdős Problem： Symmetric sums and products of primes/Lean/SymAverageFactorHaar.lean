import Mathlib
open MeasureTheory Filter Topology
namespace Sym.Average
variable {Ω A : Type*} [MeasurableSpace Ω] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]

private def translations (ν : Measure A) : AddSubgroup A where
  carrier := {a | ν.map (fun x => x + a) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ν.map (fun x => x + a) = ν at ha
    change ν.map (fun x => x + b) = ν at hb
    have e := congrArg (Measure.map (fun x => x + b)) ha
    rw [Measure.map_map (by fun_prop) (by fun_prop),hb] at e
    simpa [Function.comp_def,add_assoc] using e
  neg_mem' := by
    intro a ha
    change ν.map (fun x => x + a) = ν at ha
    have e := congrArg (Measure.map (fun x => x + -a)) ha
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at e
    simpa [Function.comp_def] using e.symm

private theorem closed_translations (ν : Measure A) [IsProbabilityMeasure ν] :
    IsClosed (translations ν : Set A) := by
  have aux (f : BoundedContinuousFunction A ℝ) : Continuous (fun a : A => ∫ x, f (x + a) ∂ν) := by
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · intro a
      exact (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · intro a
      exact Filter.Eventually.of_forall fun x => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x => f.continuous.comp (continuous_const.add continuous_id)
  have eq : (translations ν : Set A) =
      ⋂ f : BoundedContinuousFunction A ℝ, {a | (∫ x, f (x + a) ∂ν) = ∫ x, f x ∂ν} := by
    ext a
    change ν.map (fun x => x + a) = ν ↔ _
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    have hm : Measurable (fun x : A => x + a) := by fun_prop
    constructor
    · intro ha f
      rw [← integral_map hm.aemeasurable f.continuous.aestronglyMeasurable, ha]
    · intro h
      haveI : IsProbabilityMeasure (ν.map (fun x => x + a)) := ⟨by rw [Measure.map_apply hm .univ]; simp⟩
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro f
      rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [eq]
  exact isClosed_iInter fun f => isClosed_eq (aux f) continuous_const
theorem invariant_closure {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} {z : Ω → A} {α : A}
    (hT : MeasurePreserving T μ μ) (hz : Measurable z)
    (h : ∀ᵐ x ∂μ, z (T x) = z x + α)
    (a : A) (ha : a ∈ (AddSubgroup.zmultiples α).topologicalClosure) :
    MeasurePreserving (fun x => x + a) (μ.map z) (μ.map z) := by
  haveI : IsProbabilityMeasure (μ.map z) := ⟨by rw [Measure.map_apply hz .univ]; simp⟩
  have hα : α ∈ translations (μ.map z) := by
    change (μ.map z).map (fun x => x + α) = μ.map z
    rw [Measure.map_map (by fun_prop) hz]
    calc
      _ = μ.map (z ∘ T) := Measure.map_congr (h.mono fun _ e => e.symm)
      _ = _ := by rw [← Measure.map_map hz hT.measurable,hT.map_eq]
  exact ⟨by fun_prop,AddSubgroup.topologicalClosure_minimal _
    (AddSubgroup.zmultiples_le.mpr hα) (closed_translations _) ha⟩
#print axioms invariant_closure

theorem invariant_haar {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} {z : Ω → A} {α : A}
    (hT : MeasurePreserving T μ μ) (hz : Measurable z)
    (h : ∀ᵐ x ∂μ, z (T x) = z x + α)
    (hd : DenseRange (fun n : ℤ => n • α)) : Measure.IsAddHaarMeasure (μ.map z) := by
  haveI : IsProbabilityMeasure (μ.map z) := ⟨by rw [Measure.map_apply hz .univ]; simp⟩
  haveI : Measure.IsAddLeftInvariant (μ.map z) := by
    constructor
    intro a
    have ha : a ∈ (AddSubgroup.zmultiples α).topologicalClosure := by
      refine closure_mono (t := (AddSubgroup.zmultiples α : Set A)) ?_ (hd a)
      rintro _ ⟨n,rfl⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩
    simpa only [add_comm a] using (invariant_closure hT hz h a ha).map_eq
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (μ.map z) Set.univ isCompact_univ
    (by simp) (by simp) (by simp)
#print axioms invariant_haar
end Sym.Average
