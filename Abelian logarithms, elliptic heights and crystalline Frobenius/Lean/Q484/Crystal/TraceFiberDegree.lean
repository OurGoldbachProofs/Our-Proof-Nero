import Mathlib

namespace Q484.Crystal

variable {P Q : Type*} [AddGroup P] [AddGroup Q]

def traceFiberEquivKer (φ : P →+ Q) (q : Q) (p : P) (hp : φ p = q) :
    (φ ⁻¹' ({q} : Set Q)) ≃ φ.ker where
  toFun x := ⟨x.val - p, by
    change φ (x.val - p) = 0
    rw [map_sub, show φ x.val = q from x.property, hp, sub_self]⟩
  invFun y := ⟨y.val + p, by
    change φ (y.val + p) = q
    rw [map_add, show φ y.val = 0 from y.property, hp, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val p)
  right_inv y := Subtype.ext (add_sub_cancel_right y.val p)

theorem trace_fiber_card (φ : P →+ Q) (q : Q) (hne : (φ ⁻¹' ({q} : Set Q)).Nonempty) :
    Nat.card (φ ⁻¹' ({q} : Set Q)) = Nat.card φ.ker := by
  obtain ⟨p,hp⟩ := hne
  exact Nat.card_congr (traceFiberEquivKer φ q p hp)

theorem trace_fiber_degree {L M U : Type*} [Field L] [Field M] [Field U]
    [Algebra L M] [Algebra L U] (φ : P →+ Q) (pull : M →ₐ[L] U)
    (sep : letI := pull.toRingHom.toAlgebra; Algebra.IsSeparable M U)
    (fiber : letI := pull.toRingHom.toAlgebra
             ∃ q : Q, (φ ⁻¹' ({q} : Set Q)).Nonempty ∧
               Nat.card (φ ⁻¹' ({q} : Set Q)) = Field.finSepDegree M U) :
    letI := pull.toRingHom.toAlgebra
    Module.finrank M U = Nat.card φ.ker := by
  let : Algebra M U := pull.toRingHom.toAlgebra
  have : Algebra.IsSeparable M U := sep
  obtain ⟨q,hne,hq⟩ := fiber
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable, ← hq]
  exact trace_fiber_card φ q hne

end Q484.Crystal
