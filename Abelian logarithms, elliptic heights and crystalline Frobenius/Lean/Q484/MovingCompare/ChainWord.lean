import Q484.MovingCompare.ChainTransport

namespace Q484.MovingCompare
open Q484.Upper

variable {K J I L : Type} [Field K] [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] [Fintype I] [DecidableEq I]

theorem ordered_field_product (e : (∀ j, X j) ≃ I)
    (Z : L → Matrix I I K) (U : L → ∀ j, Matrix (X j) (X j) K)
    (w : List L)
    (h : ∀ l ∈ w, ∀ x y, Z l (e x) (e y) = ∏ j, U l j (x j) (y j))
    (x y : ∀ j, X j) :
    (w.map Z).prod (e x) (e y) =
      ∏ j, (w.map fun l => U l j).prod (x j) (y j) := by
  induction w generalizing x with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    by_cases he : x = y
    · subst y
      simp
    rw [Matrix.one_apply, if_neg (show e x ≠ e y from fun hxy => he (e.injective hxy))]
    obtain ⟨j,hj⟩ := not_forall.mp (mt funext he)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Matrix.one_apply, if_neg hj]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [← e.sum_comp (fun i => Z a (e x) i * (w.map Z).prod i (e y)),
      Fintype.prod_sum (fun j (t : X j) => U a j (x j) t *
        (w.map fun l => U l j).prod t (y j))]
    apply Finset.sum_congr rfl
    intro t _
    rw [h a (by simp), ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) t,
      Finset.prod_mul_distrib]

end Q484.MovingCompare

