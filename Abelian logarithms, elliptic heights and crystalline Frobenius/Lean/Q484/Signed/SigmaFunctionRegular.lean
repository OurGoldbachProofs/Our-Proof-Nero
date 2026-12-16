import Q484.Signed.SigmaFunctionCharts
import Q484.Signed.SigmaCoordinateDedekind
import Q484.Signed.SigmaCoordinateField
import Q484.Signed.SigmaRegularCurve

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal PowerSeries

set_option maxHeartbeats 1800000 in
theorem sigma_function_regular {K V : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [IsAlgClosed K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) {v : PowerSeries K} (d : SigmaFormalChart E v) :
    let u := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)
    let w := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.root E.toAffine.polynomial)
    IsDedekindDomain E.toAffine.CoordinateRing ∧
    ∃ F : E.toAffine.Point → E.toAffine.FunctionField →ₐ[K] LaurentSeries K,
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 u =
        algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v) ∧
      -(F 0 u) / F 0 w = algebraMap (PowerSeries K) (LaurentSeries K) d.t ∧
      (∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
        traceExpansion (F (Point.some x y h) u) x ∧ traceExpansion (F (Point.some x y h) w) y) ∧
      ∀ (ι : V → E.toAffine.FunctionField), Function.Injective ι →
      ∀ (expand : V → E.toAffine.Point → PowerSeries K) (cst : K → V),
      (∀ c, ι (cst c) = algebraMap K E.toAffine.FunctionField c) →
      (∀ x q, algebraMap (PowerSeries K) (LaurentSeries K) (expand x q) =
        algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F q (ι x)) →
      ∀ x : V, (∀ q, X^2 ∣ expand x q) → ∃ c, x = cst c := by
  intro u w
  obtain ⟨F,ou,ow,src,hv,ht,charts⟩ := sigma_function_charts E h1 h3 d
  rw [equation_iff] at src
  obtain ⟨hd,hr⟩ := sigma_coordinate_dedekind E.toAffine (F 0) u w ou src
  refine ⟨hd,F,hv,ht,charts,?_⟩
  intro ι hi expand cst hc he
  let R := Algebra.adjoin K ({u,w} : Set E.toAffine.FunctionField)
  letI : IsDedekindDomain R := hr
  letI : IsFractionRing R E.toAffine.FunctionField := sigma_function_field_fraction E.toAffine
  let x₀ : R := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let y₀ : R := ⟨w, Algebra.subset_adjoin (by simp)⟩
  have affine := trace_curve_valuations E.toAffine F R x₀ y₀ rfl src charts
  exact sigma_regular_curve E F u w ou ow src affine ι hi expand cst hc he

end Q484.Signed
