import Q484.Crystal.TraceGenericTranslate
import Q484.Crystal.TraceGenericFraction
import Q484.Crystal.TraceTranslatedFamily

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Filter
variable {L : Type*} [Field L] [DecidableEq L]

set_option maxHeartbeats 750000 in
structure TraceAtlas (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    [DecidableEq V.FunctionField] where
  F : V.Point → V.FunctionField →ₐ[L] LaurentSeries L
  τ : V.Point → V.FunctionField →ₐ[L] V.FunctionField
  zero : τ 0 = AlgHom.id L V.FunctionField
  add : ∀ P Q, τ (P + Q) = (τ P).comp (τ Q)
  action : ∀ P, ∀ b : Bool, τ P (if b then traceGenericY V else traceGenericX V) =
    affineCoords _ (Point.some _ _ (trace_generic_nonsingular V) +
      traceKernelPoint V V.FunctionField P) b
  translate : ∀ P Q z, F P (τ Q z) = F (P + Q) z
  expansion : ∀ x y : L, ∀ h : V.Nonsingular x y,
    traceExpansion (F (Point.some x y h) (traceGenericX V)) x ∧
    traceExpansion (F (Point.some x y h) (traceGenericY V)) y
  affine : traceAffineValuations F (Algebra.adjoin L
    ({traceGenericX V,traceGenericY V} : Set V.FunctionField))
  regular : ∀ z, ∀ᶠ P in cofinite, 0 ≤ (F P z).order
  ox : (F 0 (traceGenericX V)).order = -2
  oy : (F 0 (traceGenericY V)).order = -3
  param : -F 0 (traceGenericX V) / F 0 (traceGenericY V) =
    algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X

set_option maxHeartbeats 600000 in
theorem trace_atlas [IsAlgClosed L] (V : WeierstrassCurve.Affine L)
    [V.IsElliptic] [DecidableEq V.FunctionField] : Nonempty (TraceAtlas V) := by
  let u := traceGenericX V
  let v := traceGenericY V
  have frac : IsFractionRing (Algebra.adjoin L ({u,v} : Set V.FunctionField)) V.FunctionField :=
    trace_generic_fraction V
  obtain ⟨f,ou,ov,hz⟩ := trace_laurent_origin V
  obtain ⟨τ,action⟩ := trace_generic_translate V
  have ext (a b : V.FunctionField →ₐ[L] V.FunctionField)
      (hx : a u = b u) (hy : a v = b v) : a = b := trace_generic_ext V a b hx hy
  have hp := trace_generic_nonsingular V
  obtain ⟨zero,add⟩ := trace_translation_law V u v hp (trace_transcendental f u ou) ext τ action
  obtain ⟨F,h0,tr,exp,aff,reg⟩ := trace_translated_family V u v hp f ou ov ext τ action
  refine ⟨⟨F,τ,zero,add,action,tr,exp,aff,reg,?_,?_,?_⟩⟩
  · rw [h0]; exact ou
  · rw [h0]; exact ov
  · rw [h0]; exact hz

end Q484.Crystal

