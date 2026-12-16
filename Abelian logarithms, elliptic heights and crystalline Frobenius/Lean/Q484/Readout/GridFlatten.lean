import Q484.Readout.GridPerm

namespace Q484.Readout
noncomputable section

variable (I : Type) (N : ℕ) [NeZero N]

def gridResidueEquiv : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun x := (x.val : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := by
    apply Fin.ext
    exact (ZMod.val_natCast N x.val).trans (Nat.mod_eq_of_lt x.isLt)

/-- Matrix coordinates are read in row-column order from the column labels. -/
def gridBlockEquiv : GridBlock I N ≃ (I ⊕ (I × I) → Fin N) where
  toFun p := Sum.elim (fun i => gridResidueEquiv N (p.1 i))
    (fun ij => gridResidueEquiv N (p.2 ij.2 ij.1))
  invFun f := (fun i => (gridResidueEquiv N).symm (f (.inl i)),
    fun j i => (gridResidueEquiv N).symm (f (.inr (i,j))))
  left_inv p := by
    apply Prod.ext
    · funext i
      exact (gridResidueEquiv N).symm_apply_apply _
    · funext j i
      exact (gridResidueEquiv N).symm_apply_apply _
  right_inv f := by
    funext x
    rcases x with i | ⟨i,j⟩ <;> exact (gridResidueEquiv N).apply_symm_apply _

@[simp] theorem gridBlockEquiv_inl (p : GridBlock I N) (i : I) :
    gridBlockEquiv I N p (.inl i) = gridResidueEquiv N (p.1 i) := rfl

@[simp] theorem gridBlockEquiv_inr (p : GridBlock I N) (ij : I × I) :
    gridBlockEquiv I N p (.inr ij) = gridResidueEquiv N (p.2 ij.2 ij.1) := rfl

variable (k : ℕ)

def gridRowsEquiv : (Fin k → GridBlock I N) ≃ (Fin k × (I ⊕ (I × I)) → Fin N) where
  toFun p x := gridBlockEquiv I N (p x.1) x.2
  invFun f j := (gridBlockEquiv I N).symm (fun i => f (j,i))
  left_inv p := by
    funext j
    exact (gridBlockEquiv I N).symm_apply_apply (p j)
  right_inv f := by
    funext x
    exact congrFun ((gridBlockEquiv I N).apply_symm_apply (fun i => f (x.1,i))) x.2

@[simp] theorem gridRowsEquiv_apply (p : Fin k → GridBlock I N) (x : Fin k × (I ⊕ (I × I))) :
    gridRowsEquiv I N k p x = gridBlockEquiv I N (p x.1) x.2 := rfl

variable [Fintype I]

def gridFlatten : (Fin k → GridBlock I N) ≃
    (Fin (Fintype.card (Fin k × (I ⊕ (I × I)))) → Fin N) :=
  (gridRowsEquiv I N k).trans (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.refl _))

theorem gridFlatten_apply (p : Fin k → GridBlock I N)
    (j : Fin (Fintype.card (Fin k × (I ⊕ (I × I))))) :
    gridFlatten I N k p j =
      gridRowsEquiv I N k p ((Fintype.equivFin (Fin k × (I ⊕ (I × I)))).symm j) := rfl

@[simp] theorem gridFlatten_index (p : Fin k → GridBlock I N) (x : Fin k × (I ⊕ (I × I))) :
    gridFlatten I N k p (Fintype.equivFin _ x) = gridBlockEquiv I N (p x.1) x.2 := by
  rw [gridFlatten_apply, Equiv.symm_apply_apply, gridRowsEquiv_apply]

end
end Q484.Readout
