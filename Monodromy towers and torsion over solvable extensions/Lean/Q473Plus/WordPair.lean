import Q473Plus.WordDualRange
namespace Q473Plus
open Surface Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

def wordPair : (Fin n ⊕ Fin n → R) ≃+ ((Fin n → R) × (Fin n → R)) where
  toFun v := (v ∘ Sum.inl,v ∘ Sum.inr)
  invFun x := Sum.elim x.1 x.2
  left_inv v := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def wordAction (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (x : (Fin n → R) × (Fin n → R)) :=
  wordPair R n (M.mulVec ((wordPair R n).symm x))

theorem wordAction_blocks (M N : Matrix (Fin n) (Fin n) R)
    (x : (Fin n → R) × (Fin n → R)) :
    wordAction R n (fromBlocks M 0 0 N) x = (M.mulVec x.1,N.mulVec x.2) := by
  unfold wordAction
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  rfl

theorem wordAction_continuous [TopologicalSpace R] [IsTopologicalRing R]
    (x : (Fin n → R) × (Fin n → R)) : Continuous (fun M => wordAction R n M x) := by
  have c : Continuous (wordPair R n) :=
    (continuous_pi fun i => continuous_apply (Sum.inl i)).prodMk
      (continuous_pi fun i => continuous_apply (Sum.inr i))
  exact c.comp (continuous_id.matrix_mulVec continuous_const)

theorem wordAction_compat (g : Matrix.GeneralLinearGroup (Fin (2*n)) R) (x : Fin (2*n) → R) :
    wordPair R n (blockVector R n (g.val.transpose.mulVec x)) =
      wordAction R n (wordProject R n g) (wordPair R n (blockVector R n x)) := by
  rw [blockMatrix_transpose_mulVec,wordAction,AddEquiv.symm_apply_apply]
  rfl
end Q473Plus
