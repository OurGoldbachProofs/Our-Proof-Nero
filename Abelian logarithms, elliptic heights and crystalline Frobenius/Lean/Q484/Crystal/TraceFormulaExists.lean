import Q484.Crystal.TraceFormulaCompose
import Q484.Crystal.TraceGenericFraction

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
  [DecidableEq V.FunctionField]

theorem trace_formula_fraction (V : WeierstrassCurve.Affine L) (z : V.FunctionField) :
    ∃ P Q : MvPolynomial Bool L, aeval (traceFormulaCoords V) Q ≠ 0 ∧
      z = aeval (traceFormulaCoords V) P / aeval (traceFormulaCoords V) Q := by
  let R := Algebra.adjoin L ({traceGenericX V,traceGenericY V} : Set V.FunctionField)
  letI : IsFractionRing R V.FunctionField := trace_generic_fraction V
  have gen (a : R) : ∃ P : MvPolynomial Bool L, aeval (traceFormulaCoords V) P = a.val := by
    have hR : R ≤ (aeval (traceFormulaCoords V) : MvPolynomial Bool L →ₐ[L] V.FunctionField).range := by
      apply Algebra.adjoin_le
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · refine ⟨X false, ?_⟩
        change aeval (traceFormulaCoords V) (X false : MvPolynomial Bool L) = traceFormulaCoords V false
        rw [aeval_X]
      obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨X true, ?_⟩
      change aeval (traceFormulaCoords V) (X true : MvPolynomial Bool L) = traceFormulaCoords V true
      rw [aeval_X]
    exact hR a.property
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R z
  obtain ⟨P,hP⟩ := gen a
  obtain ⟨Q,hQ⟩ := gen b
  refine ⟨P,Q,?_,?_⟩
  · rw [hQ]
    exact fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  · rw [hP,hQ]
    exact he.symm

theorem trace_formula_nonzero (A : TraceAtlas V) (Q : MvPolynomial Bool L)
    (hn : aeval (traceFormulaCoords V) Q ≠ 0) :
    ∀ᶠ p in cofinite, eval (affineCoords V p) Q ≠ 0 := by
  let z := aeval (traceFormulaCoords V) Q
  filter_upwards [trace_polynomial_formula A Q,A.regular z,A.regular z⁻¹] with p h hz hi
  have mul := trace_coeff_zero_mul _ _ hz hi
  rw [← map_mul, mul_inv_cancel₀ hn, map_one] at mul
  rw [← h]
  change (A.F p z).coeff 0 ≠ 0
  intro he
  rw [he,zero_mul] at mul
  simpa using mul

theorem trace_formula_exists (A : TraceAtlas V) (φ : V.Point →+ W.Point)
    (f : W.FunctionField →ₐ[L] V.FunctionField) (hf : tracePullEval A φ f) :
    ∃ P Q : Bool → MvPolynomial Bool L,
      (∀ b, f (traceFormulaCoords W b) =
        aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b)) ∧
      ∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
        eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
          affineCoords W (φ p) b := by
  choose P Q h using fun b => trace_formula_fraction V (f (traceFormulaCoords W b))
  refine ⟨P,Q,fun b => (h b).2,?_⟩
  unfold tracePullEval at hf
  apply Filter.eventually_all.mpr
  intro b
  filter_upwards [hf, trace_formula_nonzero A (Q b) (h b).1,
    trace_rational_formula A (P b) (Q b)] with p hp hn he
  refine ⟨hn,?_⟩
  rw [← he hn, ← (h b).2]
  cases b
  · exact hp.1
  · exact hp.2

end Q484.Crystal




