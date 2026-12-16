import Q484.Crystal.TraceLaurentOrigin
import Q484.Crystal.TraceTranslateTranscendental
import Q484.Crystal.TraceGenericExt
import Q484.Crystal.TracePointMap

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_generic_nonsingular (V : WeierstrassCurve.Affine L) [V.IsElliptic] :
    (V.map (algebraMap L V.FunctionField)).toAffine.Nonsingular
      (traceGenericX V) (traceGenericY V) := by
  obtain ⟨u,v,ou,_,h,_⟩ := Q484.Signed.sigma_laurent_long V
  obtain ⟨f,hu,hv⟩ := trace_generic_embedding V u v
    (trace_transcendental (AlgHom.id L (LaurentSeries L)) u ou) h
  apply trace_source_nonsingular
  apply (show Function.Injective f from f.injective)
  simp only [map_add,map_mul,map_pow,f.commutes,hu,hv]
  exact h

theorem trace_generic_at_point (V : WeierstrassCurve.Affine L)
    (P : (V.map (algebraMap L U)).toAffine.Point)
    (h : Transcendental L (affineCoords _ P false)) :
    ∃ f : V.FunctionField →ₐ[L] U, ∀ b : Bool,
      f (if b then traceGenericY V else traceGenericX V) = affineCoords _ P b := by
  cases P with
  | zero => exact (h isAlgebraic_zero).elim
  | some x y hp =>
    obtain ⟨f,hx,hy⟩ := trace_generic_embedding V x y h ((equation_iff ..).mp hp.1)
    refine ⟨f,?_⟩
    intro b
    cases b
    · exact hx
    · exact hy

theorem trace_generic_translate [IsAlgClosed L] (V : WeierstrassCurve.Affine L)
    [V.IsElliptic] [DecidableEq V.FunctionField] :
    ∃ τ : V.Point → V.FunctionField →ₐ[L] V.FunctionField, ∀ P, ∀ b : Bool,
      τ P (if b then traceGenericY V else traceGenericX V) =
        affineCoords (V.map (algebraMap L V.FunctionField)).toAffine
          (Point.some _ _ (trace_generic_nonsingular V) +
            traceKernelPoint V V.FunctionField P) b := by
  obtain ⟨f,hx,_,_⟩ := trace_laurent_origin V
  have h (P : V.Point) := trace_generic_at_point V _ (trace_translate_transcendental V _ _
    (trace_generic_nonsingular V) (trace_transcendental f _ hx) P)
  exact ⟨fun P => (h P).choose,fun P => (h P).choose_spec⟩

end Q484.Crystal


