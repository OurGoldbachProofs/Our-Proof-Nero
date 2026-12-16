import Q484.Mixed.MarkPermutation
import Q484.Readout.GridComplete

namespace Q484.General
open Q484.Readout Q484.Mixed
noncomputable section

variable {I : Type} {N : ℕ} [NeZero N]

def markAddEquiv (b : I → ZMod N) : FullGrid I N ≃+ FullGrid I N where
  toFun x := (x.1, x.2.1 + (x.1.val : ZMod N) • b, x.2.2)
  invFun x := (x.1, x.2.1 - (x.1.val : ZMod N) • b, x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change x.2.1 + y.2.1 + ((x.1 + y.1).val : ZMod N) • b =
      x.2.1 + (x.1.val : ZMod N) • b + (y.2.1 + (y.1.val : ZMod N) • b)
    rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, add_smul]
    abel

theorem markAddEquiv_apply (b : I → ZMod N) (x : FullGrid I N) :
    markAddEquiv b x = (x.1, x.2.1 + x.1.val • b, x.2.2) := by
  change (x.1, x.2.1 + (x.1.val : ZMod N) • b, x.2.2) = _
  rw [Nat.cast_smul_eq_nsmul]

theorem markAddEquiv_perm (b : I → ZMod N) :
    (markAddEquiv b).toEquiv =
      markPermutation (Equiv.refl (FullGrid I N)) Fin.val b := by
  ext x : 1
  exact (markAddEquiv_apply b x).trans
    (markPermutation_apply (Equiv.refl (FullGrid I N)) Fin.val b x).symm

def markMulEquiv (b : I → ZMod N) :
    Multiplicative (FullGrid I N) ≃* Multiplicative (FullGrid I N) where
  toFun x := Multiplicative.ofAdd (markAddEquiv b x.toAdd)
  invFun x := Multiplicative.ofAdd ((markAddEquiv b).symm x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := congrArg Multiplicative.ofAdd ((markAddEquiv b).map_add x.toAdd y.toAdd)

theorem markMulEquiv_perm (b : I → ZMod N) (x : Multiplicative (FullGrid I N)) :
    (markMulEquiv b x).toAdd =
      markPermutation (Equiv.refl (FullGrid I N)) Fin.val b x.toAdd :=
  congrArg (fun f : Equiv.Perm (FullGrid I N) => f x.toAdd) (markAddEquiv_perm b)

end
end Q484.General
