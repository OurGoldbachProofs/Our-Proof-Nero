import Q484.Tensor.Moving

namespace Q484.Tensor

/- Lines 778–809. A square chain followed by a rectangular endpoint.
   Each intermediate index is free. The terminal factor is included. -/
variable {I J K T : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]

def pathFactor (D : Matrix I J K) (j : J) :
    (L : List (Matrix I I K)) → I → (Fin L.length → I) → Fin (L.length + 1) → K
  | [], i, _, _ => D i j
  | A :: L, i, p, t =>
    Fin.cases (A i (p 0)) (pathFactor D j L (p 0) (fun k => p k.succ)) t

theorem pathExpansion (L : List (Matrix I I K)) (D : Matrix I J K) (i : I) (j : J) :
    (L.prod * D) i j = ∑ p : Fin L.length → I, ∏ t, pathFactor D j L i p t := by
  induction L generalizing i with
  | nil => simp [pathFactor]
  | cons A L ih =>
    rw [List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply]
    let e := Fin.consEquiv (fun _ : Fin (L.length + 1) => I)
    refine Eq.trans ?_ (Equiv.sum_comp e (fun p => ∏ t, pathFactor D j (A :: L) i p t))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Eq.trans ?_ (Fin.prod_univ_succ (n := L.length + 1)
      (fun t => pathFactor D j (A :: L) i (e (a,p)) t)).symm
    simp [e, pathFactor, Fin.consEquiv]

/-- Matrix of the tensor power in the product basis. -/
def pathTensor [Fintype T] (M : Matrix I J K) : Matrix (T → I) (T → J) K :=
  Matrix.of fun i j => ∏ t, M (i t) (j t)

theorem pathTensorMul [Fintype T] [DecidableEq T]
    (A : Matrix I I K) (D : Matrix I J K) :
    pathTensor (T := T) (A * D) = pathTensor A * pathTensor D := by
  ext i j
  simp only [pathTensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  rfl

theorem pathTensorExpansion [Fintype T] [DecidableEq T]
    (L : List (Matrix I I K)) (D : Matrix I J K) (i : T → I) (j : T → J) :
    pathTensor (L.prod * D) i j =
      ∑ p : T → Fin L.length → I, ∏ a : T × Fin (L.length + 1),
        pathFactor D (j a.1) L (i a.1) (p a.1) a.2 := by
  simp only [pathTensor, Matrix.of_apply, pathExpansion]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_prod_type]

omit [Fintype I] [DecidableEq I] [CommSemiring K] in
theorem pathTensorLength [Fintype T] (L : List (Matrix I I K)) :
    Fintype.card (T × Fin (L.length + 1)) = Fintype.card T * (L.length + 1) := by
  simp

end Q484.Tensor
