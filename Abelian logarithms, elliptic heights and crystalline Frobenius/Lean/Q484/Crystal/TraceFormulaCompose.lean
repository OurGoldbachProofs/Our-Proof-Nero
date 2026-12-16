import Q484.Crystal.TraceRationalFormula
import Q484.Crystal.TraceGenericExt

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V W D : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic] [D.IsElliptic]
  [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

def tracePullEval (A : TraceAtlas V) (φ : V.Point →+ W.Point)
    (f : W.FunctionField →ₐ[L] V.FunctionField) : Prop :=
  ∀ᶠ p in cofinite,
    (A.F p (f (traceGenericX W))).coeff 0 = affineCoords W (φ p) false ∧
    (A.F p (f (traceGenericY W))).coeff 0 = affineCoords W (φ p) true

theorem trace_formula_eval (A : TraceAtlas V) (φ : V.Point →+ W.Point)
    (f : W.FunctionField →ₐ[L] V.FunctionField)
    (P Q : Bool → MvPolynomial Bool L)
    (generic : ∀ b, f (traceFormulaCoords W b) =
      aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b))
    (formula : ∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
      eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
        affineCoords W (φ p) b) : tracePullEval A φ f := by
  have coord (b : Bool) : ∀ᶠ p in cofinite,
      (A.F p (f (traceFormulaCoords W b))).coeff 0 = affineCoords W (φ p) b := by
    filter_upwards [formula,trace_rational_formula A (P b) (Q b)] with p hp he
    rw [generic,he (hp b).1,(hp b).2]
  exact (coord false).and (coord true)

theorem trace_formula_all (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (f : W.FunctionField →ₐ[L] V.FunctionField) (hf : tracePullEval A φ f)
    (z : W.FunctionField) :
    ∀ᶠ p in cofinite, (A.F p (f z)).coeff 0 = (B.F (φ p) z).coeff 0 := by
  unfold tracePullEval at hf
  have h := hf.and ((trace_kernel_cofinite φ).eventually (trace_atlas_eval B))
  exact trace_germ_pullback A B φ f
    (h.mono fun _ hp => hp.1.1.trans hp.2.1.symm)
    (h.mono fun _ hp => hp.1.2.trans hp.2.2.symm) z

theorem trace_formula_compose (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker] (ψ : W.Point →+ D.Point)
    (f : W.FunctionField →ₐ[L] V.FunctionField)
    (g : D.FunctionField →ₐ[L] W.FunctionField)
    (hf : tracePullEval A φ f) (hg : tracePullEval B ψ g) :
    tracePullEval A (ψ.comp φ) (f.comp g) := by
  unfold tracePullEval at hg ⊢
  have pull := trace_formula_all A B φ f hf
  filter_upwards [pull (g (traceGenericX D)), pull (g (traceGenericY D)),
    (trace_kernel_cofinite φ).eventually hg] with p hx hy hp
  exact ⟨hx.trans hp.1, hy.trans hp.2⟩

theorem trace_formula_unique [Infinite V.Point] (A : TraceAtlas V)
    (φ : V.Point →+ W.Point) (f g : W.FunctionField →ₐ[L] V.FunctionField)
    (hf : tracePullEval A φ f) (hg : tracePullEval A φ g) : f = g := by
  unfold tracePullEval at hf hg
  apply trace_generic_ext W f g
  · apply trace_function_injective A.F A.regular
    apply Germ.coe_eq.mpr
    filter_upwards [hf,hg] with p hp hq
    exact hp.1.trans hq.1.symm
  · apply trace_function_injective A.F A.regular
    apply Germ.coe_eq.mpr
    filter_upwards [hf,hg] with p hp hq
    exact hp.2.trans hq.2.symm

end Q484.Crystal
