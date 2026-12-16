import Q484.Crystal.TraceKernelShift

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] (V : WeierstrassCurve L)
    (U : Type*) [Field U] [Algebra L U] [DecidableEq U]

noncomputable def traceKernelPointHom :
    V.toAffine.Point →+ (V.map (algebraMap L U)).toAffine.Point :=
  Point.map (W' := V.toAffine) (Algebra.ofId L U)

theorem traceKernelPointHom_apply (P : V.toAffine.Point) :
    traceKernelPointHom V U P = traceKernelPoint V U P := by
  cases P <;> rfl

theorem traceKernelPoint_add (P Q : V.toAffine.Point) :
    traceKernelPoint V U (P + Q) = traceKernelPoint V U P + traceKernelPoint V U Q := by
  simp only [← traceKernelPointHom_apply, map_add]

variable {U}

noncomputable def tracePointMap (f : U →ₐ[L] U) :
    AddMonoid.End (V.map (algebraMap L U)).toAffine.Point :=
  Point.map (W' := V.toAffine) f

theorem tracePointMap_fixed (f : U →ₐ[L] U) (P : V.toAffine.Point) :
    tracePointMap V f (traceKernelPoint V U P) = traceKernelPoint V U P := by
  rw [← traceKernelPointHom_apply]
  exact Point.map_baseChange (W' := V.toAffine) f P

theorem tracePointMap_some (f : U →ₐ[L] U) {x y : U}
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular x y) :
    ∃ h : (V.map (algebraMap L U)).toAffine.Nonsingular (f x) (f y),
      tracePointMap V f (Point.some x y hp) = Point.some (f x) (f y) h :=
  ⟨(V.toAffine.baseChange_nonsingular f.injective ..).mpr hp, rfl⟩

end Q484.Crystal
