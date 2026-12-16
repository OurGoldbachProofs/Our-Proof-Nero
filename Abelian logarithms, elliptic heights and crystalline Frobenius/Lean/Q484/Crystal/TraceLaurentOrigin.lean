import Q484.Crystal.PrimeToPChart
import Q484.Crystal.TraceTranscendental
import Q484.Signed.SigmaLaurentLong

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial
variable {L : Type*} [Field L]

noncomputable def traceGenericX (V : WeierstrassCurve.Affine L) : V.FunctionField :=
  algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X)

noncomputable def traceGenericY (V : WeierstrassCurve.Affine L) : V.FunctionField :=
  algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial)

theorem trace_generic_embedding {U : Type*} [Field U] [Algebra L U]
    (V : WeierstrassCurve.Affine L) (u v : U)
    (hu : Transcendental L u)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆) :
    ∃ f : V.FunctionField →ₐ[L] U, f (traceGenericX V) = u ∧ f (traceGenericY V) = v := by
  obtain ⟨e,hx,hy⟩ := primeToPChartEquiv V u v hu src
  let g := (Algebra.adjoin L ({u,v} : Set U)).val.comp e.toAlgHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let f : V.FunctionField →ₐ[L] U := IsFractionRing.liftAlgHom hg
  have he (a : V.CoordinateRing) : f (algebraMap V.CoordinateRing V.FunctionField a) = g a :=
    IsFractionRing.lift_algebraMap hg a
  exact ⟨f,(he _).trans hx,(he _).trans hy⟩

theorem trace_laurent_origin (V : WeierstrassCurve.Affine L) :
    ∃ f : V.FunctionField →ₐ[L] LaurentSeries L,
      (f (traceGenericX V)).order = -2 ∧ (f (traceGenericY V)).order = -3 ∧
      -f (traceGenericX V) / f (traceGenericY V) =
        algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X := by
  obtain ⟨u,v,ou,ov,h,hz⟩ := Q484.Signed.sigma_laurent_long V
  obtain ⟨f,hu,hv⟩ := trace_generic_embedding V u v
    (trace_transcendental (AlgHom.id L (LaurentSeries L)) u ou) h
  refine ⟨f,?_⟩
  rw [hu,hv]
  exact ⟨ou,ov,hz⟩

end Q484.Crystal
