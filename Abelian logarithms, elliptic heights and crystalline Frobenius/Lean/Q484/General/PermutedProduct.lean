import Q484.Local.SharedWave
namespace Q484.General
open Q484.Local MvPolynomial
variable {X Ξ F W : Type} [Fintype X] [DecidableEq X] [Field F]

theorem permuted_product (π : Equiv.Perm X) (Z : Ξ → Matrix X X F) (w : List Ξ) :
    (w.map fun j => waveShear π (Z j)).prod = waveShear π (w.map Z).prod := by
  induction w with
  | nil =>
    ext i j : 1
    simp only [List.map_nil, List.prod_nil, waveShear, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq]
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, waveShear_mul]

theorem permuted_eval_product (π : Equiv.Perm X) (Z : Ξ → Matrix X X F) (w : List Ξ)
    (P : Matrix X X (MvPolynomial W F)) (a : W → F)
    (h : P.map (eval a) = (w.map Z).prod) :
    (waveShear π P).map (eval a) = (w.map fun j => waveShear π (Z j)).prod := by
  rw [permuted_product, ← h]
  rfl
end Q484.General
