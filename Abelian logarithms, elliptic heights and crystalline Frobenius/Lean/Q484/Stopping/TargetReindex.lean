import Q484.Criterion.ColumnRange

namespace Q484.Stopping

open Q484.Criterion

variable {κ κ' : Type} {n : ℕ}

def targetEquiv (N : ℕ) (e : κ' ≃ κ) : (κ → ZMod N) ≃+ (κ' → ZMod N) where
  toFun v i := v (e i)
  invFun v i := v (e.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl

theorem columnMap_target (N : ℕ) (e : κ' ≃ κ) (A : Matrix κ (Fin n) ℤ) :
    ColumnMap N (A.submatrix e id) =
      (targetEquiv N e).toAddMonoidHom.comp (ColumnMap N A) := by
  apply AddMonoidHom.ext
  intro v
  funext i
  rfl

variable [Fintype κ] [Fintype κ']

theorem columnMap_target_apply (N : ℕ) (e : κ' ≃ κ) (B : Matrix (Fin n) κ ℤ)
    (v : κ → ZMod N) :
    ColumnMap N (B.submatrix id e) (targetEquiv N e v) = ColumnMap N B v := by
  funext i
  exact Equiv.sum_comp e (fun j => (B i j : ZMod N) * v j)

theorem columnMap_target_split (N : ℕ) (e : κ' ≃ κ)
    (A : Matrix κ (Fin n) ℤ) (B : Matrix (Fin n) κ ℤ) (h : B * A = 1) :
    Function.LeftInverse (ColumnMap N (B.submatrix id e))
      (ColumnMap N (A.submatrix e id)) := by
  intro v
  exact (columnMap_target_apply N e B (ColumnMap N A v)).trans (columnMap_split N A B h v)

end Q484.Stopping
