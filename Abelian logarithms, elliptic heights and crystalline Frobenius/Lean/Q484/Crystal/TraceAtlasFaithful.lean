import Q484.Crystal.TraceAtlas
import Q484.Crystal.TraceKernelFaithful

namespace Q484.Crystal
open WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L]
  {V : WeierstrassCurve.Affine L} [V.IsElliptic] [DecidableEq V.FunctionField]

theorem TraceAtlas.faithful_action (A : TraceAtlas V) {H : Type*} [Group H]
    (kernel : H → V.Point) (hinj : Function.Injective kernel)
    (h₁ : kernel 1 = 0) (hmul : ∀ a b, kernel (a * b) = kernel a + kernel b) :
    ∃ _act : MulSemiringAction H V.FunctionField, SMulCommClass H L V.FunctionField ∧
      FaithfulSMul H V.FunctionField ∧
      ∀ (a : H) (z : V.FunctionField), a • z = A.τ (kernel a) z := by
  have hu : traceGenericX V ≠ 0 := by
    intro h
    have ox := A.ox
    rw [h, map_zero, HahnSeries.order_zero] at ox
    omega
  exact trace_kernel_faithful_action V (traceGenericX V) (traceGenericY V)
    (trace_generic_nonsingular V) hu A.τ A.zero A.add A.action kernel hinj h₁ hmul

theorem TraceAtlas.subgroup_action (A : TraceAtlas V) (S : AddSubgroup V.Point) :
    ∃ _act : MulSemiringAction (Multiplicative S) V.FunctionField,
      SMulCommClass (Multiplicative S) L V.FunctionField ∧
      FaithfulSMul (Multiplicative S) V.FunctionField ∧
      ∀ (a : Multiplicative S) (z : V.FunctionField), a • z = A.τ (a.toAdd : V.Point) z := by
  exact A.faithful_action (fun a : Multiplicative S => (a.toAdd : V.Point))
    (fun a b h => congrArg Multiplicative.ofAdd
      (show a.toAdd = b.toAdd from Subtype.ext h)) rfl (fun _ _ => rfl)

end Q484.Crystal
