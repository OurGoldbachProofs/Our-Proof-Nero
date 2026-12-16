import Q484.Crystal.TraceFormulaChart
import Q484.Crystal.TraceFiberDegree
import Q484.Crystal.TraceKernelRational
import Q484.Crystal.TraceSeparableModel

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
universe k₀ l₀

variable {k : Type k₀} {L : Type l₀} [Field k] [Field L] [DecidableEq L]
  [Algebra k L] [IsAlgClosed L] [Infinite L]

inductive TraceSep (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    (d : ℕ) : Prop where
  | mk (φ : V.Point →+ W.Point) [Finite φ.ker] (card : Nat.card φ.ker = d)
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (separable : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable W.FunctionField V.FunctionField)
    (fiber : letI := pull.toRingHom.toAlgebra;
      ∃ q : W.Point, (φ ⁻¹' ({q} : Set W.Point)).Nonempty ∧
        Nat.card (φ ⁻¹' ({q} : Set W.Point)) = Field.finSepDegree W.FunctionField V.FunctionField)
    (P Q : Bool → MvPolynomial Bool L)
    (generic : ∀ b, pull (traceFormulaCoords W b) =
      aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b))
    (formula : ∀ᶠ p in cofinite, ∀ b,
      eval (affineCoords V p) (Q b) ≠ 0 ∧
      eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
        affineCoords W (φ p) b) : TraceSep V W d

theorem trace_sep_chart (j : L) (K : Subfield L)
    (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) [T.IsElliptic] (W : WeierstrassCurve.Affine L)
    [W.IsElliptic] (d : ℕ)
    (torsion : ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (h : TraceSep (T.map K.subtype).toAffine W d) :
    PrimeToPChart.{k₀,l₀,l₀,l₀,l₀} (k := k) j W := by
  cases h with
  | mk φ card pull separable fiber P Q generic formula =>
    exact trace_formula_chart j K sep T _ W rfl φ
      (trace_kernel_rational K T _ W rfl φ d card torsion) pull
      (trace_fiber_degree φ pull separable fiber) P Q generic formula

end Q484.Crystal
