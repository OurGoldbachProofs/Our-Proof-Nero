import Q473Plus.Effect.Transport

namespace Q473Plus.Effect.Swap
variable {I J T U K : Type*} [Fintype I] [Fintype J] [Fintype T] [Fintype U]
    [Field K]

def pairMatrix (P Q : Matrix J I K) : Matrix (J × J) (I × I) K :=
  Matrix.of fun ij ab => P ij.1 ab.1 * Q ij.2 ab.2

theorem pairMatrix_mul {N : Type*} (P Q : Matrix J I K) (A B : Matrix I N K) :
    pairMatrix P Q * pairMatrix A B = pairMatrix (P * A) (Q * B) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [pairMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem pairMatrix_inv [DecidableEq I] (P : Matrix J I K) (Q : Matrix I J K)
    (h : Q * P = 1) : pairMatrix Q Q * pairMatrix P P = 1 := by
  rw [pairMatrix_mul, h]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [pairMatrix, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem pairMatrix_change [DecidableEq U]
    (P : Matrix J I K) (e d : T → Matrix I I K)
    (e' d' : T → Matrix J J K) (unit dual : U → Matrix J J K)
    (A : Matrix T U K) (B : Matrix U T K) (inv : B * A = 1)
    (he : ∀ t, P * e t = e' t * P) (hd : ∀ t, P * d t = d' t * P)
    (ce : ∀ t i a, e' t i a = ∑ u, A t u * unit u i a)
    (cd : ∀ t j b, d' t j b = ∑ v, B v t * dual v j b) :
    pairMatrix P P * (∑ t, pairMatrix (e t) (d t)) =
      (∑ u, pairMatrix (unit u) (dual u)) * pairMatrix P P := by
  have hsum : (∑ t, pairMatrix (e' t) (d' t)) =
      (∑ u, pairMatrix (unit u) (dual u)) := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [Matrix.sum_apply, pairMatrix, Matrix.of_apply, ce, cd]
    exact dual_change A B inv (fun u => unit u i a) (fun u => dual u j b)
  rw [← hsum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [pairMatrix_mul, pairMatrix_mul, he, hd]

end Q473Plus.Effect.Swap
