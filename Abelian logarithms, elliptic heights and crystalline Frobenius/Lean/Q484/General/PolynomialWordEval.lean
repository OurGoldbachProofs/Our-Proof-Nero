import Mathlib
namespace Q484.General
open MvPolynomial
variable {X Ξ F W : Type} [Fintype X] [DecidableEq X] [Field F]

theorem polynomial_word_eval (letters : Ξ → Matrix X X (MvPolynomial W F))
    (a : W → F) (w : List Ξ) :
    (w.map letters).prod.map (eval a) = (w.map fun l => (letters l).map (eval a)).prod := by
  induction w with
  | nil =>
    ext i j : 1
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Matrix.map_apply]
    split <;> simp
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
end Q484.General
