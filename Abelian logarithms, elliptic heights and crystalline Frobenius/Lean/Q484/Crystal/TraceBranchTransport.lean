import Mathlib

namespace Q484.Crystal
variable {H W : Type*} [CommRing H] [CommRing W] (q : H ≃+* W) (a : W)

noncomputable def traceBranchTransport :
    (H ⧸ Ideal.span ({1 - q.symm a} : Set H)) ≃+*
      (W ⧸ Ideal.span ({1 - a} : Set W)) :=
  Ideal.quotientEquiv _ _ q (by
    rw [Ideal.map_span,Set.image_singleton,map_sub,map_one,
      RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply])

@[simp] theorem trace_branch_transport_mk (x : H) :
    traceBranchTransport q a (Ideal.Quotient.mk (Ideal.span {1 - q.symm a}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - a}) (q x) := rfl

@[simp] theorem trace_branch_transport_symm_mk (y : W) :
    (traceBranchTransport q a).symm (Ideal.Quotient.mk (Ideal.span {1 - a}) y) =
      Ideal.Quotient.mk (Ideal.span {1 - q.symm a}) (q.symm y) := rfl

theorem trace_branch_transport_square :
    (traceBranchTransport q a).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {1 - q.symm a})) =
      (Ideal.Quotient.mk (Ideal.span {1 - a})).comp q.toRingHom := by
  apply RingHom.ext
  intro x
  exact trace_branch_transport_mk q a x

end Q484.Crystal
