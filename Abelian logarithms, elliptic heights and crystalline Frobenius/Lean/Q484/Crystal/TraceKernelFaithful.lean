import Q484.Crystal.TraceKernelShift
import Q484.Crystal.TraceKernelAction

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {L U H : Type*} [Field L] [Field U] [Algebra L U] [Group H]

theorem trace_kernel_point_injective (V : WeierstrassCurve L) (U : Type*)
    [Field U] [Algebra L U] : Function.Injective (traceKernelPoint V U) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨a,b,g⟩) e
  · rfl
  · cases e
  · cases e
  · simp only [traceKernelPoint, Point.some.injEq] at e ⊢
    exact ⟨(algebraMap L U).injective e.1, (algebraMap L U).injective e.2⟩

theorem trace_kernel_faithful [DecidableEq U] [MulSemiringAction H U]
    (V : WeierstrassCurve L) (u v : U)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v) (hu : u ≠ 0)
    (kernel : H → V.toAffine.Point) (hinj : Function.Injective kernel)
    (action : ∀ a : H, ∀ b : Bool, a • (if b then v else u) =
      affineCoords _ (Point.some u v hp + traceKernelPoint V U (kernel a)) b) :
    FaithfulSMul H U := by
  have nz (a : H) : Point.some u v hp + traceKernelPoint V U (kernel a) ≠ 0 := by
    intro he
    have ex : a • u = affineCoords _ (Point.some u v hp +
        traceKernelPoint V U (kernel a)) false := action a false
    rw [he] at ex
    exact hu ((MulAction.injective a) (ex.trans (smul_zero a).symm))
  constructor
  intro a b h
  apply hinj
  apply trace_kernel_point_injective V U
  apply add_left_cancel (a := Point.some u v hp)
  apply affineCoords_inj _ (nz a) (nz b)
  funext i
  rw [← action, ← action, h]

theorem trace_kernel_faithful_action [DecidableEq L] [DecidableEq U]
    (V : WeierstrassCurve L) (u v : U)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v) (hu : u ≠ 0)
    (τ : V.toAffine.Point → U →ₐ[L] U)
    (h₀ : τ 0 = AlgHom.id L U) (hadd : ∀ P Q, τ (P + Q) = (τ P).comp (τ Q))
    (action : ∀ P, ∀ b : Bool, τ P (if b then v else u) =
      affineCoords _ (Point.some u v hp + traceKernelPoint V U P) b)
    (kernel : H → V.toAffine.Point) (hinj : Function.Injective kernel)
    (h₁ : kernel 1 = 0) (hmul : ∀ a b, kernel (a * b) = kernel a + kernel b) :
    ∃ _act : MulSemiringAction H U, SMulCommClass H L U ∧ FaithfulSMul H U ∧
      ∀ (a : H) (z : U), a • z = τ (kernel a) z := by
  obtain ⟨act, comm, eq⟩ := trace_kernel_action τ h₀ hadd kernel h₁ hmul
  refine ⟨act, comm, trace_kernel_faithful V u v hp hu kernel hinj ?_, eq⟩
  intro a b
  exact (eq a _).trans (action (kernel a) b)

end Q484.Crystal
