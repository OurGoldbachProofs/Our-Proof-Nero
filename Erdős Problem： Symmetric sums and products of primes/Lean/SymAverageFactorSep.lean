import Mathlib
open MeasureTheory
open scoped ENNReal
namespace Sym.Average
theorem lp_sep {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 P) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : MeasurableSpace.CountablyGenerated Ω := by infer_instance
  have : MeasureTheory.IsSeparable P := by infer_instance
  have : SecondCountableTopology (Lp ℂ 2 P) := by infer_instance
  infer_instance
#print axioms lp_sep
end Sym.Average
