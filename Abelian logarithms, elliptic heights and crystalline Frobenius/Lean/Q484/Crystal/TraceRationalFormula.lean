import Q484.Crystal.TraceRationalPullback
import Q484.Crystal.TraceFunctionGerm

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V : WeierstrassCurve.Affine L} [V.IsElliptic] [DecidableEq V.FunctionField]

noncomputable def traceFormulaCoords (V : WeierstrassCurve.Affine L) (b : Bool) :
    V.FunctionField := if b then traceGenericY V else traceGenericX V

private theorem trace_formula_mul (A : TraceAtlas V) (x y : V.FunctionField) :
    ∀ᶠ p in cofinite, (A.F p (x * y)).coeff 0 =
      (A.F p x).coeff 0 * (A.F p y).coeff 0 := by
  have h := map_mul (trace_function_germ A.F A.regular) x y
  change ((fun p => (A.F p (x * y)).coeff 0) : Germ (cofinite : Filter V.Point) L) =
    ((fun p => (A.F p x).coeff 0) : Germ (cofinite : Filter V.Point) L) *
      ((fun p => (A.F p y).coeff 0) : Germ (cofinite : Filter V.Point) L) at h
  rw [← Germ.coe_mul] at h
  exact Germ.coe_eq.mp h

theorem trace_polynomial_formula (A : TraceAtlas V) (P : MvPolynomial Bool L) :
    ∀ᶠ p in cofinite, (A.F p (aeval (traceFormulaCoords V) P)).coeff 0 =
      eval (affineCoords V p) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards with p
    rw [aeval_C, (A.F p).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      eval_C]
    simp
  | add P Q hp hq =>
    filter_upwards [hp,hq] with p h₁ h₂
    rw [map_add, map_add, HahnSeries.coeff_add, h₁, h₂, map_add]
  | mul_X P b hp =>
    filter_upwards [hp, trace_atlas_eval A,
      trace_formula_mul A (aeval (traceFormulaCoords V) P) (traceFormulaCoords V b)]
      with p h₁ h₂ h₃
    rw [map_mul, aeval_X, h₃, h₁, map_mul, eval_X]
    cases b
    · exact congrArg (fun a => eval (affineCoords V p) P * a) h₂.1
    · exact congrArg (fun a => eval (affineCoords V p) P * a) h₂.2

theorem trace_rational_formula (A : TraceAtlas V) (P Q : MvPolynomial Bool L) :
    ∀ᶠ p in cofinite, eval (affineCoords V p) Q ≠ 0 →
      (A.F p (aeval (traceFormulaCoords V) P / aeval (traceFormulaCoords V) Q)).coeff 0 =
        eval (affineCoords V p) P / eval (affineCoords V p) Q := by
  let x := aeval (traceFormulaCoords V) P
  let y := aeval (traceFormulaCoords V) Q
  filter_upwards [trace_polynomial_formula A P, trace_polynomial_formula A Q,
    trace_formula_mul A (x / y) y] with p hp hq hm
  intro hn
  have ny : y ≠ 0 := by
    intro h
    apply hn
    rw [← hq]
    change (A.F p y).coeff 0 = 0
    simp [h]
  apply (eq_div_iff hn).mpr
  rw [← hq, ← hp]
  rw [div_mul_cancel₀ x ny] at hm
  exact hm.symm

end Q484.Crystal
