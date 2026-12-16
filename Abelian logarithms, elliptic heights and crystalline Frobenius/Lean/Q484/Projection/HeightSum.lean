import Q484.Local.CoefficientHeight

namespace Q484.Projection
open NumberField Q484.Local

theorem heightSum {F J : Type*} [Field F] [NumberField F] [Fintype J]
    (s : Finset (FinitePlace F)) (f : J → FinitePlace F → ℝ)
    (a : J → InfinitePlace F → ℝ) :
    coefficientCost s (fun v => ∑ j, f j v) (fun v => ∑ j, a j v) =
      ∑ j, coefficientCost s (f j) (a j) := by
  classical
  suffices ∀ t : Finset J,
      coefficientCost s (fun v => ∑ j ∈ t, f j v) (fun v => ∑ j ∈ t, a j v) =
        ∑ j ∈ t, coefficientCost s (f j) (a j) from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp [coefficientCost]
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    rw [coefficientCost_add, ih]

end Q484.Projection
