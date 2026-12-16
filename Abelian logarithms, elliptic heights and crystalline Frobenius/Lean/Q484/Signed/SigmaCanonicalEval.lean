import Q484.Signed.SigmaCanonical
import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceCofiniteRegular

namespace Q484.Signed
open Q484.Crystal Filter WeierstrassCurve.Affine MvPolynomial

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    [DecidableEq K] {E : WeierstrassCurve K} [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v)

private theorem sigma_chart_coeff {w : LaurentSeries K} {x : K}
    (h : traceExpansion w x) : w.coeff 0 = x := by
  obtain ⟨a,rfl,ha⟩ := h
  change (a : LaurentSeries K).coeff 0 = x
  simpa [PowerSeries.coeff_coe] using ha

set_option maxHeartbeats 1200000 in
theorem sigma_canonical_regular (R : E.toAffine.FunctionField) :
    ∀ᶠ P in cofinite, 0 ≤ (sigmaCanonical h1 h3 d P R).order := by
  obtain ⟨ox,_,eq,_,_,chart⟩ := sigmaCanonical_spec h1 h3 d
  rw [equation_iff] at eq
  let S := Algebra.adjoin K ({traceGenericX E.toAffine,traceGenericY E.toAffine} :
    Set E.toAffine.FunctionField)
  letI : IsFractionRing S E.toAffine.FunctionField := trace_generic_fraction E.toAffine
  let x : S := ⟨traceGenericX E.toAffine, Algebra.subset_adjoin (by simp)⟩
  let y : S := ⟨traceGenericY E.toAffine, Algebra.subset_adjoin (by simp)⟩
  exact trace_cofinite_regular_curve E.toAffine (sigmaCanonical h1 h3 d) S x y rfl eq
    (fun a b h => (chart a b h).2) ox R

set_option maxHeartbeats 1500000 in
theorem sigma_canonical_eval (A : TraceAtlas E.toAffine) (R : E.toAffine.FunctionField) :
    ∀ᶠ P in cofinite, 0 ≤ (sigmaCanonical h1 h3 d P R).order ∧
      (sigmaCanonical h1 h3 d P R).coeff 0 = (A.F P R).coeff 0 := by
  let F := sigmaCanonical h1 h3 d
  have reg : ∀ x, ∀ᶠ P in cofinite, 0 ≤ (F P x).order := sigma_canonical_regular h1 h3 d
  have hm (a b : E.toAffine.FunctionField) :
      ∀ᶠ P in cofinite, (F P (a*b)).coeff 0 = (F P a).coeff 0 * (F P b).coeff 0 := by
    filter_upwards [reg a, reg b] with P ha hb
    rw [map_mul, trace_coeff_zero_mul _ _ ha hb]
  have coords (b : Bool) : ∀ᶠ P in cofinite,
      (F P (traceFormulaCoords E.toAffine b)).coeff 0 = affineCoords E.toAffine P b := by
    obtain ⟨_,_,_,_,_,chart⟩ := sigmaCanonical_spec h1 h3 d
    filter_upwards [show ∀ᶠ P : E.toAffine.Point in cofinite, P ≠ 0 from
      Filter.eventually_cofinite.mpr (by simp)] with P hp
    cases P with
    | zero => exact (hp rfl).elim
    | some a c h =>
      cases b
      · exact sigma_chart_coeff (chart a c h).2.1
      · exact sigma_chart_coeff (chart a c h).2.2
  have poly (B : MvPolynomial Bool K) : ∀ᶠ P in cofinite,
      (F P (aeval (traceFormulaCoords E.toAffine) B)).coeff 0 =
        eval (affineCoords E.toAffine P) B := by
    induction B using MvPolynomial.induction_on with
    | C c =>
      filter_upwards with P
      rw [aeval_C, (F P).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, eval_C]
      simp
    | add B C hb hc =>
      filter_upwards [hb,hc] with P hB hC
      rw [map_add, map_add, HahnSeries.coeff_add, hB, hC, map_add]
    | mul_X B b hb =>
      filter_upwards [hb,coords b,hm (aeval (traceFormulaCoords E.toAffine) B)
        (traceFormulaCoords E.toAffine b)] with P hB hc hmul
      rw [map_mul, aeval_X, hmul, hB, hc, map_mul, eval_X]
  obtain ⟨B,C,hC,rfl⟩ := trace_formula_fraction E.toAffine R
  let a := aeval (traceFormulaCoords E.toAffine) B
  let b := aeval (traceFormulaCoords E.toAffine) C
  filter_upwards [reg (a/b), poly B, poly C, hm (a/b) b,
    trace_formula_nonzero A C hC, trace_rational_formula A B C] with P hr hb hc hmul hn he
  refine ⟨hr,?_⟩
  rw [he hn]
  apply (eq_div_iff hn).mpr
  rw [← hc, ← hb]
  rw [div_mul_cancel₀ a hC] at hmul
  exact hmul.symm

end Q484.Signed
