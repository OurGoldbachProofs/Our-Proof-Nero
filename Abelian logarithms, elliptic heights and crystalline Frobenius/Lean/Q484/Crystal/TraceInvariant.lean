import Q484.Crystal.TracePoles

namespace Q484.Crystal

variable {L U : Type*} [Field L] [Field U] [Algebra L U]
    (H : Type*) [Group H] [MulSemiringAction H U] [SMulCommClass H L U]
    (R : Submodule L U)

/-- Fixed elements lying in an arbitrary subspace, without a stability assumption. -/
def invariantPart : Submodule L U where
  carrier := {x | x ∈ R ∧ ∀ h : H, h • x = x}
  zero_mem' := ⟨R.zero_mem, fun h => smul_zero h⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨R.add_mem hx.1 hy.1, fun h => by rw [smul_add, hx.2 h, hy.2 h]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨R.smul_mem a hx.1, fun h => by rw [smul_comm h a x, hx.2 h]⟩

@[simp] theorem mem_invariantPart (x : U) :
    x ∈ invariantPart H R ↔ x ∈ R ∧ ∀ h : H, h • x = x := Iff.rfl

theorem invariantPart_le : invariantPart H R ≤ R := fun _ hx => hx.1

theorem trace_mem_invariantPart [Fintype H] (x : U) (hx : ∀ h : H, h • x ∈ R) :
    (∑ h : H, h • x) ∈ invariantPart H R :=
  ⟨R.sum_mem fun h _ => hx h, trace_translate_invariant x⟩

end Q484.Crystal
