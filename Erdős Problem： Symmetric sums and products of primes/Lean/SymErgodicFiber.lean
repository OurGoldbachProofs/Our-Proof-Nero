import SymErgodicInvariant

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace SymPrime

variable {X : Type*} [m : MeasurableSpace X] [StandardBorelSpace X]

private theorem ae_push {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {g : A → B} {p : B → Prop}
    (hg : Measurable g) (hp : MeasurableSet {x | p x}) (h : ∀ x, p (g x)) :
    ∀ᵐ x ∂ν.map g, p x :=
  (ae_map_iff hg.aemeasurable hp).mpr (Filter.Eventually.of_forall h)

theorem ae_fiber {f : X → ℝ} (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hf : Measurable[invField T] f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ (invField T) x, f y = f x := by
  have h := invField_le T
  apply ae_of_ae_trim h
  apply Measure.ae_ae_of_ae_compProd (p := fun z : X × X => f z.2 = f z.1)
  rw [compProd_trim_condExpKernel h]
  have diag : @Measurable X (X × X) m ((invField T).prod m) Function.diag :=
    (measurable_id'' h).prodMk measurable_id
  have he : MeasurableSet[(invField T).prod m] {z : X × X | f z.2 = f z.1} :=
    measurableSet_eq_fun ((hf.mono h le_rfl).comp measurable_snd) (hf.comp measurable_fst)
  exact @ae_push X (X × X) m ((invField T).prod m) μ Function.diag (fun z => f z.2 = f z.1) diag he (fun _ => rfl)

#print axioms ae_fiber
end SymPrime
