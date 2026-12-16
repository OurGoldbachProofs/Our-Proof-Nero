import Q484.Local.SharedWave
namespace Q484.General
open Q484.Local MvPolynomial
variable {F X W Ξ : Type} [Field F] [Fintype X] [DecidableEq X]

theorem constant_word (Z : Ξ → Matrix X X F) (w : List Ξ) :
    (w.map fun j => (Z j).map (C : F →+* MvPolynomial W F)).prod =
      (w.map Z).prod.map C := by
  induction w with
  | nil =>
    ext i j : 1
    simp only [List.map_nil, List.prod_nil, Matrix.map_apply, Matrix.one_apply]
    split <;> simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.map_apply, map_mul, map_sum]

theorem constant_corrected_bound (τ : F →+* ℂ) (a : W → F)
    (Z : Ξ → Matrix X X F) (w : List Ξ)
    (π : Equiv.Perm X) (correction lift : Matrix X X F) {B L : ℝ}
    (hb : ∀ i j, ‖τ (((w.map Z).prod * correction) i j)‖ ≤ B)
    (hl : ∀ i j, ‖τ (lift i j)‖ ≤ L) (i j : X) :
    ‖τ (eval a ((waveShear π (w.map fun l => (Z l).map C).prod * (waveShear π correction).map C +
      lift.map C : Matrix X X (MvPolynomial W F)) i j))‖ ≤ B + L := by
  rw [constant_word, waveShear_polynomial]
  have he : ((w.map Z).prod.map (C : F →+* MvPolynomial W F) * correction.map C) =
      ((w.map Z).prod * correction).map C := by
    ext u v : 1
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  rw [he]
  simp only [waveShear, Matrix.add_apply, Matrix.submatrix_apply, Matrix.map_apply,
    map_add, eval_C]
  exact (norm_add_le _ _).trans (add_le_add (hb (π i) (π j)) (hl i j))
end Q484.General
