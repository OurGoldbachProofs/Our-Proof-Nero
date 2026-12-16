import Q484.Crystal.TraceFiniteChart
import Q484.Crystal.TraceRationalFormula

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine
universe k₀ l₀

set_option maxHeartbeats 800000 in
theorem trace_formula_chart {k : Type k₀} {L : Type l₀} [Field k] [Field L]
    [DecidableEq L] [Algebra k L] [IsAlgClosed L] [Infinite L]
    (j : L) (K : Subfield L) (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] (hV : V = T.map K.subtype)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (rational : ∀ P, φ P = 0 → P ≠ 0 → ∀ b, affineCoords V P b ∈ K)
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = Nat.card φ.ker)
    (P Q : Bool → MvPolynomial Bool L)
    (generic : ∀ b, pull (traceFormulaCoords W b) =
      aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b))
    (formula : ∀ᶠ p in cofinite, ∀ b,
      eval (affineCoords V p) (Q b) ≠ 0 ∧
      eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
        affineCoords W (φ p) b) :
    PrimeToPChart.{k₀,l₀,l₀,l₀,l₀} (k := k) j W := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  apply trace_finite_chart j K sep T V W hV A φ rational pull degree
  have coord (b : Bool) : ∀ᶠ p in cofinite,
      (A.F p (pull (traceFormulaCoords W b))).coeff 0 = affineCoords W (φ p) b := by
    filter_upwards [formula,trace_rational_formula A (P b) (Q b)] with p hp he
    rw [generic,he (hp b).1,(hp b).2]
  exact (coord false).and (coord true)

end Q484.Crystal
