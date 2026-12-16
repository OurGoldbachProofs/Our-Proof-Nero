import Q484.General.PolynomialWordEval

namespace Q484.General
open MvPolynomial

theorem weighted_word_eval {Ξ Ω ι F X W : Type} [Field F] [Fintype X] [DecidableEq X]
    (Z : Ω → Matrix X X F) (S : Finset ι) (f : Ξ → ι → Ω)
    (weight : Ξ → ι → MvPolynomial W F) (origin : W → F) (word : List Ξ) :
    (word.map fun q => ∑ j ∈ S, weight q j • (Z (f q j)).map C).prod.map (eval origin) =
      (word.map fun q => ∑ j ∈ S, eval origin (weight q j) • Z (f q j)).prod := by
  rw [polynomial_word_eval]
  have h (q : Ξ) :
      (∑ j ∈ S, weight q j • (Z (f q j)).map C).map (eval origin) =
        ∑ j ∈ S, eval origin (weight q j) • Z (f q j) := by
    ext i y : 1
    simp [Matrix.sum_apply, map_sum]
  simp only [h]
end Q484.General
