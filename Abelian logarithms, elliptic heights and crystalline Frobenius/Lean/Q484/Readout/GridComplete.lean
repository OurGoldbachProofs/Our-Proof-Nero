import Q484.Readout.GridFlatten

namespace Q484.Readout
open Q484.Main
noncomputable section

abbrev FullGrid (I : Type) (N : ℕ) := Fin N × GridBlock I N

variable (I : Type) (N : ℕ) [NeZero N]

def fullGridEquiv : FullGrid I N ≃ (Letter I → Fin N) where
  toFun p := Sum.elim (fun _ => p.1) (gridBlockEquiv I N p.2)
  invFun f := (f (.inl ()), (gridBlockEquiv I N).symm (fun j => f (.inr j)))
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact (gridBlockEquiv I N).symm_apply_apply p.2
  right_inv f := by
    funext x
    rcases x with _ | j
    · rfl
    · exact congrFun ((gridBlockEquiv I N).apply_symm_apply (fun j => f (.inr j))) j

@[simp] theorem fullGridEquiv_inl (p : FullGrid I N) :
    fullGridEquiv I N p (.inl ()) = p.1 := rfl

@[simp] theorem fullGridEquiv_inr (p : FullGrid I N) (j : I ⊕ (I × I)) :
    fullGridEquiv I N p (.inr j) = gridBlockEquiv I N p.2 j := rfl

theorem fullGridEquiv_cast (p : FullGrid I N) :
    (fun j => ((fullGridEquiv I N p j).val : ZMod N)) =
      globalRow p.1.val p.2.1 p.2.2 := by
  funext j
  rcases j with (_ | i | ij)
  · rfl
  · exact ZMod.natCast_zmod_val (p.2.1 i)
  · exact ZMod.natCast_zmod_val (p.2.2 ij.2 ij.1)

variable (k : ℕ)

def fullGridRowsEquiv : (Fin k → FullGrid I N) ≃ (Fin k × (Letter I) → Fin N) where
  toFun p x := fullGridEquiv I N (p x.1) x.2
  invFun f j := (fullGridEquiv I N).symm (fun i => f (j,i))
  left_inv p := by
    funext j
    exact (fullGridEquiv I N).symm_apply_apply (p j)
  right_inv f := by
    funext x
    exact congrFun ((fullGridEquiv I N).apply_symm_apply (fun i => f (x.1,i))) x.2

@[simp] theorem fullGridRowsEquiv_apply (p : Fin k → FullGrid I N) (x : Fin k × (Letter I)) :
    fullGridRowsEquiv I N k p x = fullGridEquiv I N (p x.1) x.2 := rfl

variable [Fintype I]

def fullGridFlatten : (Fin k → FullGrid I N) ≃
    (Fin (Fintype.card (Fin k × (Letter I))) → Fin N) :=
  (fullGridRowsEquiv I N k).trans (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.refl _))

theorem fullGridFlatten_apply (p : Fin k → FullGrid I N)
    (j : Fin (Fintype.card (Fin k × (Letter I)))) :
    fullGridFlatten I N k p j =
      fullGridRowsEquiv I N k p ((Fintype.equivFin (Fin k × (Letter I))).symm j) := rfl

@[simp] theorem fullGridFlatten_index (p : Fin k → FullGrid I N) (x : Fin k × (Letter I)) :
    fullGridFlatten I N k p (Fintype.equivFin _ x) = fullGridEquiv I N (p x.1) x.2 := by
  rw [fullGridFlatten_apply, Equiv.symm_apply_apply, fullGridRowsEquiv_apply]

theorem fullGridFlatten_cast (p : Fin k → FullGrid I N) (j : Fin k) (i : Letter I) :
    ((fullGridFlatten I N k p (Fintype.equivFin _ (j,i))).val : ZMod N) =
      globalRow (p j).1.val (p j).2.1 (p j).2.2 i := by
  rw [fullGridFlatten_index]
  exact congrFun (fullGridEquiv_cast I N (p j)) i

end
end Q484.Readout
