import Q484.Readout.ShiftResidue

namespace Q484.Readout
noncomputable section
open scoped Fin.CommRing

variable {n d : ℕ} (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
  {N : ℕ} [NeZero N]

@[simp] theorem shiftRow_inl (x : FullGrid (Fin n) N) :
    shiftRow h x (h.symm (.inl ())) = (x.1.val : ZMod N) := by
  simp [shiftRow, Option.elim]

@[simp] theorem shiftRow_none (x : FullGrid (Fin n) N) (i : Fin n) :
    shiftRow h x (h.symm (.inr (none, i))) = x.2.1 i := by
  simp [shiftRow, Option.elim]

@[simp] theorem shiftRow_some (x : FullGrid (Fin n) N) (j i : Fin n) :
    shiftRow h x (h.symm (.inr (some j, i))) = x.2.2 j i := by
  simp [shiftRow, Option.elim]

private def unshiftRow (y : Fin d → ZMod N) : FullGrid (Fin n) N :=
  (gridResidueEquiv N (y (h.symm (.inl ()))),
    fun i => y (h.symm (.inr (none, i))),
    fun j i => y (h.symm (.inr (some j, i))))

variable (N) in
def shiftQ : Multiplicative (FullGrid (Fin n) N) ≃* Multiplicative (Fin d → ZMod N) where
  toFun x := Multiplicative.ofAdd (shiftRow h x.toAdd)
  invFun y := Multiplicative.ofAdd (unshiftRow h y.toAdd)
  left_inv x := by
    change unshiftRow h (shiftRow h x.toAdd) = x.toAdd
    unfold unshiftRow
    simp only [shiftRow_inl, shiftRow_none, shiftRow_some]
    exact Prod.ext ((gridResidueEquiv N).apply_symm_apply x.toAdd.1) rfl
  right_inv y := by
    change shiftRow h (unshiftRow h y.toAdd) = y.toAdd
    funext i
    obtain ⟨a, rfl⟩ := h.symm.surjective i
    rcases a with ⟨⟩ | ⟨_ | j, k⟩
    · rw [shiftRow_inl]
      exact ZMod.natCast_zmod_val _
    · exact shiftRow_none h _ k
    · exact shiftRow_some h _ j k
  map_mul' x y := by
    change shiftRow h (x.toAdd + y.toAdd) = shiftRow h x.toAdd + shiftRow h y.toAdd
    exact funext (shiftRow_add h x.toAdd y.toAdd)

variable (N) in
@[simp] theorem shiftQ_apply (x : Multiplicative (FullGrid (Fin n) N)) :
    (shiftQ h N x).toAdd = shiftRow h x.toAdd := rfl

end
end Q484.Readout

