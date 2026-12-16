import Q484.Readout.ShiftQ

namespace Q484.Readout
noncomputable section
open scoped Fin.CommRing

variable {n N d : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
  (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
  (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

private def shiftCoordinates (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (N : ℕ) [NeZero N] :
    FullGrid (Fin n) N ≃+ (Fin d → ZMod N) where
  toFun := shiftRow h
  invFun y := ((shiftQ h N).symm (Multiplicative.ofAdd y)).toAdd
  left_inv x := congrArg Multiplicative.toAdd
    ((shiftQ h N).symm_apply_apply (Multiplicative.ofAdd x))
  right_inv y := congrArg Multiplicative.toAdd
    ((shiftQ h N).apply_symm_apply (Multiplicative.ofAdd y))
  map_add' x y := funext (shiftRow_add h x y)

def shiftTransport : (Fin d → ZMod N) ≃+ (Fin d → ZMod N) :=
  let p : FullGrid (Fin n) N ≃+ FullGrid (Fin n) N :=
    { toEquiv := fullGridPerm label hi ho Q hf g
      map_add' := fullGridPerm_add label hi ho Q hf g }
  ((shiftCoordinates h N).symm.trans p).trans (shiftCoordinates h N)

@[simp] theorem shiftTransport_apply (x : FullGrid (Fin n) N) :
    shiftTransport label hi ho Q hf g h (shiftRow h x) =
      shiftRow h (fullGridPerm label hi ho Q hf g x) := by
  change shiftRow h (fullGridPerm label hi ho Q hf g
    ((shiftCoordinates h N).symm (shiftCoordinates h N x))) = _
  rw [AddEquiv.symm_apply_apply]

end
end Q484.Readout
