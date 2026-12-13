import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace SymPrime

variable {X : Type*} [m : MeasurableSpace X] {T : X → X}

@[instance_reducible] def invField (T : X → X) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet s ∧ T ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by rw [preimage_compl, hs.2]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i => (hf i).1, by
    rw [preimage_iUnion]
    exact congrArg iUnion (funext fun i => (hf i).2)⟩

theorem measurableSet_invField {s : Set X} :
    MeasurableSet[invField T] s ↔ MeasurableSet s ∧ T ⁻¹' s = s := Iff.rfl

theorem invField_le (T : X → X) : invField T ≤ m := fun _ h => h.1

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem ae_preserving (hp : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving T (condExpKernel μ (invField T) x)
      (condExpKernel μ (invField T) x) := by
  have h := invField_le T
  let K := condExpKernel μ (invField T)
  have rect (s t : Set X) (hs : MeasurableSet[invField T] s) (ht : MeasurableSet t) :
      ((μ.trim h) ⊗ₘ K) (s ×ˢ t) = μ (s ∩ t) := by
    have diag : @Measurable X (X × X) m ((invField T).prod m) Function.diag :=
      (measurable_id'' h).prodMk measurable_id
    unfold K
    rw [compProd_trim_condExpKernel h, Measure.map_apply diag (hs.prod ht)]
    rfl
  have eq : K.map T =ᵐ[μ.trim h] K := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs ht]
    simp_rw [Kernel.map_apply' _ hp.measurable _ ht]
    rw [← Measure.compProd_apply_prod hs (hp.measurable ht), rect _ _ hs (hp.measurable ht),
      rect _ _ hs ht]
    have e := hp.measure_preimage ((invField_le T s hs).inter ht).nullMeasurableSet
    rwa [preimage_inter, (measurableSet_invField.mp hs).2] at e
  filter_upwards [ae_of_ae_trim h eq] with x hx
  refine ⟨hp.measurable, ?_⟩
  rw [Kernel.map_apply _ hp.measurable] at hx
  exact hx

#print axioms ae_preserving
end SymPrime
