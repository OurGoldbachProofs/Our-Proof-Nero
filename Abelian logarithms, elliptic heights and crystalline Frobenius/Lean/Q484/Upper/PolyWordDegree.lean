import Mathlib

namespace Q484.Upper
open MvPolynomial

variable {R V : Type*} [CommRing R] {D : ℕ}

theorem polyWordDegree {Ξ Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : Ξ → Matrix Y Y (MvPolynomial V R)) (L : List Ξ)
    (hA : ∀ a i j, (A a i j).totalDegree ≤ D) (i j : Y) :
    ((L.map A).prod i j).totalDegree ≤ L.length * D := by
  induction L generalizing i with
  | nil =>
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons,
      Nat.succ_mul, Nat.add_comm (L.length * D)]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hA a i k) (ih k))

theorem polyTensorDegree {Ridx : Type*} [Fintype Ridx]
    (P : Ridx → MvPolynomial V R) (hP : ∀ r, (P r).totalDegree ≤ D) :
    (∏ r, P r).totalDegree ≤ Fintype.card Ridx * D := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hP r))

end Q484.Upper