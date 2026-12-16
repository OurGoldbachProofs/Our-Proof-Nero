import Q484.Katz.FiniteModel
import Q484.Katz.ModelValues

namespace Q484.Katz.ModelData

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
  (G : ModelData F (PadicComplex p))

/-- The coefficient field is chosen before invoking the ordinary
unit-root comparison. Mohajer (7.1), with the short differential dX/(2Y),
is used after good reduction and passage to the common realization. -/
theorem formula_of_finite_models (hp : 5 ≤ p)
    (mohajer : 5 ≤ p → ∀ L : IntermediateField ℚ_[p] (PadicComplex p),
      FiniteDimensional ℚ_[p] L → ∀ x y : L,
      G.ordinary (shortModel (x : PadicComplex p) (y : PadicComplex p)) →
      unitCoordinate (G.frobenius (shortModel (x : PadicComplex p) (y : PadicComplex p)))
        (G.value (shortModel (x : PadicComplex p) (y : PadicComplex p)) / 12)) :
    G.formula := by
  intro x y hx hy ho
  obtain ⟨L,hL,hxL,hyL⟩ := finiteShortModel hx hy
  exact mohajer hp L hL ⟨x,hxL⟩ ⟨y,hyL⟩ ho

end Q484.Katz.ModelData
