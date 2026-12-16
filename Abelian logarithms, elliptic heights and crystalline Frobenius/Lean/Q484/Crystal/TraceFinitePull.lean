import Q484.Crystal.TraceFiniteSeparable
import Q484.Crystal.TraceGenericTranslate

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L]

private theorem trace_finite_over_x {U : Type*} [Field U] [Algebra L U]
    (V : WeierstrassCurve L) (x y : U)
    [IsFractionRing (Algebra.adjoin L ({x,y} : Set U)) U]
    (src : y^2 + algebraMap L U V.a₁*x*y + algebraMap L U V.a₃*y =
      x^3 + algebraMap L U V.a₂*x^2 + algebraMap L U V.a₄*x + algebraMap L U V.a₆) :
    Module.Finite (IntermediateField.adjoin L ({x} : Set U)) U := by
  let E := IntermediateField.adjoin L ({x} : Set U)
  let a : E := ⟨x,IntermediateField.subset_adjoin L _ (Set.mem_singleton x)⟩
  have ha : algebraMap E U a = x := rfl
  apply trace_finite_of_integral_pair (L := L) (M := E) x y
  · exact isIntegral_algebraMap (x := a)
  have hy : IsAlgebraic E y := by
    let i := algebraMap L E
    refine ⟨X^2 + (C (i V.a₁*a+i V.a₃)*X +
      C (-(a^3+i V.a₂*a^2+i V.a₄*a+i V.a₆))), (monic_X_pow_add degree_linear_lt).ne_zero, ?_⟩
    have hi (b : L) : algebraMap E U (i b) = algebraMap L U b := rfl
    simp only [map_add,map_mul,map_neg,map_pow,aeval_X,aeval_C,ha,hi]
    linear_combination src
  exact hy.isIntegral

theorem trace_curve_trdeg (V : WeierstrassCurve.Affine L) [V.IsElliptic] :
    Algebra.trdeg L V.FunctionField = 1 := by
  haveI : IsFractionRing (Algebra.adjoin L ({traceGenericX V,traceGenericY V} : Set V.FunctionField)) V.FunctionField := trace_generic_fraction V
  haveI := trace_finite_over_x V (traceGenericX V) (traceGenericY V)
    ((equation_iff ..).mp (trace_generic_nonsingular V).1)
  apply le_antisymm
  · haveI : Algebra.IsAlgebraic (Algebra.adjoin L ({traceGenericX V} : Set V.FunctionField))
        V.FunctionField := IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk L
      ({traceGenericX V} : Set V.FunctionField)
  · apply Cardinal.one_le_iff_ne_zero.mpr
    intro h
    haveI := trdeg_eq_zero_iff.mp h
    obtain ⟨f,hx,_⟩ := trace_laurent_origin V
    exact (trace_transcendental f _ hx) (Algebra.IsAlgebraic.isAlgebraic _)

theorem trace_finite_pull (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    (f : W.FunctionField →ₐ[L] V.FunctionField) :
    letI := f.toRingHom.toAlgebra
    Module.Finite W.FunctionField V.FunctionField := by
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower L W.FunctionField V.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have h := trdeg_add_eq L W.FunctionField (A := V.FunctionField)
  rw [trace_curve_trdeg W,trace_curve_trdeg V] at h
  haveI : Algebra.IsAlgebraic W.FunctionField V.FunctionField := by
    apply trdeg_eq_zero_iff.mp
    exact (Cardinal.add_eq_left_iff.mp h).resolve_left
      (fun e => Cardinal.one_lt_aleph0.not_ge (le_trans (le_max_left _ _) e))
  haveI : IsFractionRing (Algebra.adjoin L ({traceGenericX V,traceGenericY V} : Set V.FunctionField)) V.FunctionField := trace_generic_fraction V
  exact trace_finite_of_integral_pair (L := L) (M := W.FunctionField)
    (traceGenericX V) (traceGenericY V)
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral

end Q484.Crystal


