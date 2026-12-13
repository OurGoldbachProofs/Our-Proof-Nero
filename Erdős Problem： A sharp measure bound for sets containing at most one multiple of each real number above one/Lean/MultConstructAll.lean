import MultConstruct
import MultConstructMeasure
open Set MeasureTheory
namespace Multiples
theorem first_construct {T : ℝ} (lo : 3 ≤ T) (hi : T ≤ 5) :
    MeasurableSet (firstExchange T) ∧ firstExchange T ⊆ Set.Ioc 1 T ∧
    Admissible (firstExchange T) ∧
      volume (firstExchange T) = ENNReal.ofReal (3/2 + max (T - 9/2) 0 / 6) := by
  refine ⟨(first_measure hi).1, ?_, first_no hi, (first_measure hi).2⟩
  intro x hx
  rcases hx with h|h
  · exact ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  · exact ⟨by linarith [h.1], h.2.le⟩

theorem exchange_construct {T : ℝ} (lo : 5 ≤ T) :
    MeasurableSet (exchange T) ∧ exchange T ⊆ Set.Ioc 1 T ∧
    Admissible (exchange T) ∧
      volume (exchange T) = ENNReal.ofReal (19/12 + max (min T (27/4) - 20/3) 0 / 60) := by
  refine ⟨(exchange_measure T).1, ?_, exchange_admissible T, (exchange_measure T).2⟩
  intro x hx
  rcases hx with h|h
  · rcases h.1 with (a|a)|a <;> exact ⟨by linarith [a.1], by linarith [a.2]⟩
  · exact ⟨by linarith [h.1], le_trans h.2.le (min_le_left _ _)⟩

#print axioms first_construct
#print axioms exchange_construct
end Multiples
