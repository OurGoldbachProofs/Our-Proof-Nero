import Q473Plus.Lie.SparseSolve
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas

structure Slots (n r N : ℕ) where
  x : Fin n → Fin N
  P : Fin n → Fin n → Fin N
  Q : Fin n → Fin r → Fin N
  u : Fin 3 → Fin N

structure Tensors (A : Type) (n r : ℕ) where
  B : Fin n → Fin n → Fin n → A
  L : Fin n → Fin n → A
  E : Fin r → Fin n → Fin n → A
  φ : Fin 3 → Fin n → A

namespace Tensors
variable {σ R : Type} {n r N : ℕ}
  (a : Tensors (Formula ℤ σ) n r) (w : Slots n r N)

def residualRow (k : Fin n) : Row σ N :=
  (List.ofFn fun i => (List.ofFn fun j =>
    (a.B k i j,some (w.x i),some (w.x j))) ++
      [(.sub (.coeff 0) (a.L k i),none,some (w.x i))]).flatten

def splitRow (k j : Fin n) : Row σ N :=
  (List.ofFn fun i =>
    (List.ofFn fun l => [(a.B k i l,some (w.x i),some (w.P l j)),
      (a.B k i l,some (w.P i j),some (w.x l))]).flatten ++
      [(.sub (.coeff 0) (a.L k i),none,some (w.P i j))]).flatten ++
    (List.ofFn fun h => List.ofFn fun i =>
      (a.E h i j,some (w.Q k h),some (w.x i))).flatten ++
    [(.coeff (if k = j then -1 else 0),none,none)]

def detectRow : Row σ N :=
  (List.ofFn fun t => List.ofFn fun i =>
    (a.φ t i,some (w.x i),some (w.u t))).flatten ++ [(.coeff (-1),none,none)]

variable [CommRing R] (ev : MvPolynomial σ ℤ →+* R) (q : R) (y : Fin N → R)

theorem single (l : Row σ N) (c : Formula ℤ σ) (i j : Option (Fin N)) :
    rowValue ((c,i,j) :: l) ev q y =
      ev (poly id c) * i.elim q y * j.elim q y + rowValue l ev q y := by
  simp [rowValue,termValue]

theorem empty : rowValue ([] : Row σ N) ev q y = 0 := by simp [rowValue]

theorem eval_residual (k : Fin n) :
    rowValue (a.residualRow w k) ev q y =
      ∑ i, ((∑ j, ev (poly id (a.B k i j)) * y (w.x i) * y (w.x j)) -
        ev (poly id (a.L k i)) * q * y (w.x i)) := by
  unfold residualRow
  rw [rowValue_flatten]
  apply Finset.sum_congr rfl
  intro i _
  rw [rowValue_append]
  simp [rowValue,termValue,List.sum_ofFn,poly,sub_eq_add_neg]

theorem eval_detect :
    rowValue (a.detectRow w) ev q y =
      (∑ t, ∑ i, ev (poly id (a.φ t i)) * y (w.x i) * y (w.u t)) - q^2 := by
  rw [detectRow,rowValue_append,rowValue_flatten]
  simp [rowValue,termValue,List.sum_ofFn,poly,sub_eq_add_neg,sq]

end Tensors
end Q473Plus.Lie.Grid
