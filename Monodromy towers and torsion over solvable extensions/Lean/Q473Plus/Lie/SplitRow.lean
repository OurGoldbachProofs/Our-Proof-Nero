import Q473Plus.Lie.TensorRows
namespace Q473Plus.Lie.Grid.Tensors
open Q473Plus.Effect.Atlas

theorem eval_split {σ R : Type} {n r N : ℕ} [CommRing R]
    (a : Tensors (Formula ℤ σ) n r) (w : Slots n r N)
    (ev : MvPolynomial σ ℤ →+* R) (q : R) (y : Fin N → R) (k j : Fin n) :
    rowValue (a.splitRow w k j) ev q y =
      (∑ i, ((∑ l, (ev (poly id (a.B k i l)) * y (w.x i) * y (w.P l j) +
        ev (poly id (a.B k i l)) * y (w.P i j) * y (w.x l))) -
        ev (poly id (a.L k i)) * q * y (w.P i j))) +
      (∑ h, ∑ i, ev (poly id (a.E h i j)) * y (w.Q k h) * y (w.x i)) -
      (if k = j then q^2 else 0) := by
  simp only [splitRow,rowValue_append,rowValue_flatten]
  by_cases hk : k = j <;>
    simp [rowValue,termValue,List.sum_ofFn,poly,sub_eq_add_neg,sq,hk]

end Q473Plus.Lie.Grid.Tensors
