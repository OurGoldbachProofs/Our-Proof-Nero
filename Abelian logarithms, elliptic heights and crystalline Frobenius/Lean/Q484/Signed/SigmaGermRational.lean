import Q484.Signed.SigmaGermOps
import Q484.Crystal.TraceFormulaExists

namespace Q484.Signed
open Filter MvPolynomial Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [NormedField K] [CompleteSpace K] [DecidableEq K]
    {V : WeierstrassCurve.Affine K} [V.IsElliptic] [DecidableEq V.FunctionField]

theorem sigma_germ_polynomial (F : V.FunctionField →ₐ[K] LaurentSeries K)
    {z : K} (a : Bool → K)
    (ha : ∀ b, SigmaGermValue (F (traceFormulaCoords V b)) z (a b))
    (P : MvPolynomial Bool K) :
    SigmaGermValue (F (aeval (traceFormulaCoords V) P)) z (eval a P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, F.commutes, eval_C]
    exact SigmaGermValue.const z c
  | add P Q hp hq =>
    rw [map_add, map_add, map_add]
    exact hp.add hq
  | mul_X P b hp =>
    rw [map_mul, aeval_X, map_mul, map_mul, eval_X]
    exact hp.mul (ha b)

set_option maxHeartbeats 800000 in
theorem sigma_germ_rational (A : TraceAtlas V)
    (F : V.FunctionField →ₐ[K] LaurentSeries K) (R : V.FunctionField) :
    ∀ᶠ P in cofinite, ∀ z v : K, z ≠ 0 →
      SigmaGermValue (F (traceGenericX V)) z ((A.F P (traceGenericX V)).coeff 0) →
      SigmaGermValue (F (traceGenericY V)) z ((A.F P (traceGenericY V)).coeff 0) →
      SigmaGermValue (F R) z v → v = (A.F P R).coeff 0 := by
  obtain ⟨B,C,hC,rfl⟩ := trace_formula_fraction V R
  filter_upwards [trace_atlas_eval A, trace_formula_nonzero A C hC,
    trace_rational_formula A B C] with P hp hn he
  intro z v hz hx hy hv
  rw [hp.1] at hx
  rw [hp.2] at hy
  have ha (b : Bool) : SigmaGermValue (F (traceFormulaCoords V b)) z (affineCoords V P b) := by
    cases b
    · exact hx
    · exact hy
  have hm := hv.mul (sigma_germ_polynomial F _ ha C)
  rw [← map_mul, div_mul_cancel₀ _ hC] at hm
  rw [he hn]
  exact (eq_div_iff hn).mpr (hm.unique (sigma_germ_polynomial F _ ha B) hz)

end Q484.Signed
