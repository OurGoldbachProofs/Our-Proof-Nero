import SymAverageConditionalCore
open MeasureTheory Set
namespace Sym.Average
noncomputable section
variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] (P : Measure Ω)
variable [IsFiniteMeasure P] {z : Ω → K} {μ : Measure K} [IsFiniteMeasure μ] {S : Set Ω}

theorem integral_mul_proj (hz : MeasurePreserving z P μ) (hS : MeasurableSet S)
    (f : K → ℝ) (hf : Measurable f) :
    (∫ x, f (z x) * S.indicator (fun _ => (1 : ℝ)) x ∂P) = (∫ y, f y * proj P z S y ∂μ) := by
  have eq : (fun x => f (z x) * S.indicator (fun _ => (1 : ℝ)) x) =
      S.indicator (fun x => f (z x)) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [eq, integral_indicator hS]
  calc
    _ = ∫ x, f x ∂(P.restrict S).map z := (integral_map hz.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, (((P.restrict S).map z).rnDeriv μ x).toReal * f x ∂μ :=
      (integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le (proj_dom P hz S))).symm
    _ = _ := integral_congr_ae ((proj_ae P hz S).mono (fun x hx => by simp only [hx,mul_comm]))
#print axioms integral_mul_proj
end
end Sym.Average
