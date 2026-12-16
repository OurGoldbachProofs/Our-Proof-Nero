import Q484.Signed.SigmaChartFamily
import Q484.Signed.SigmaLaurentOrigin

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal PowerSeries

section
variable {K : Type*} [Field K]
variable (E : WeierstrassCurve K) (U : Type*) [Field U] [Algebra K U]
    [Algebra E.toAffine.CoordinateRing U] [IsScalarTower K E.toAffine.CoordinateRing U]
    [IsFractionRing E.toAffine.CoordinateRing U]

set_option maxHeartbeats 1300000 in
theorem sigma_chord_family [IsAlgClosed K] [E.IsElliptic]
    (u w : LaurentSeries K) (ou : u.order = -2) (ow : w.order = -3)
    (src : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation u w) :
    let X₀ := algebraMap E.toAffine.CoordinateRing U (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)
    let Y₀ := algebraMap E.toAffine.CoordinateRing U (AdjoinRoot.root E.toAffine.polynomial)
    ∃ F : E.toAffine.Point → U →ₐ[K] LaurentSeries K,
      F 0 X₀ = u ∧ F 0 Y₀ = w ∧ ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
        chordEquations (E.map (algebraMap K (LaurentSeries K))) u w
          (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y)
          (F (Point.some x y h) X₀) (F (Point.some x y h) Y₀) ∧
        traceExpansion (F (Point.some x y h) X₀) x ∧ traceExpansion (F (Point.some x y h) Y₀) y := by
  classical
  intro X₀ Y₀
  obtain ⟨f,hx,hy⟩ := sigma_chart_lift E U u w
    (trace_transcendental (AlgHom.id K (LaurentSeries K)) u ou) src
  have fin (x y : K) (h : E.toAffine.Nonsingular x y) :
      ∃ g : U →ₐ[K] LaurentSeries K,
        chordEquations (E.map (algebraMap K (LaurentSeries K))) u w
          (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y) (g X₀) (g Y₀) ∧
        traceExpansion (g X₀) x ∧ traceExpansion (g Y₀) y := by
    obtain ⟨r,s,hr,hc,ha,hb⟩ := sigma_finite_chart E u w ou ow src x y h
    obtain ⟨g,hg,hg'⟩ := sigma_chart_lift E U r s
      (sigma_chord_transcendental E u w ou ow src x y h r s hc) hr.1
    refine ⟨g,?_⟩
    change g X₀ = r at hg
    change g Y₀ = s at hg'
    rw [hg,hg']
    exact ⟨hc,ha,hb⟩
  let F : E.toAffine.Point → U →ₐ[K] LaurentSeries K
    | .zero => f
    | .some x y h => (fin x y h).choose
  exact ⟨F,hx,hy,fun x y h => (fin x y h).choose_spec⟩

end

set_option maxHeartbeats 1400000 in
theorem sigma_function_chord_charts {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [IsAlgClosed K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) {v : PowerSeries K} (d : SigmaFormalChart E v) :
    let u := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)
    let w := algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.root E.toAffine.polynomial)
    ∃ F : E.toAffine.Point → E.toAffine.FunctionField →ₐ[K] LaurentSeries K,
      (F 0 u).order = -2 ∧ (F 0 w).order = -3 ∧
      (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation u w ∧
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 u =
        algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v) ∧
      -(F 0 u) / F 0 w = algebraMap (PowerSeries K) (LaurentSeries K) d.t ∧
      ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
        chordEquations (E.map (algebraMap K (LaurentSeries K))) (F 0 u) (F 0 w)
          (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y)
          (F (Point.some x y h) u) (F (Point.some x y h) w) ∧
        traceExpansion (F (Point.some x y h) u) x ∧ traceExpansion (F (Point.some x y h) w) y := by
  intro u w
  obtain ⟨r,s,hr,hs,he,hv,ht⟩ := sigma_laurent_origin E h1 h3 d
  obtain ⟨F,hu,hw,hf⟩ := sigma_chord_family E E.toAffine.FunctionField r s hr hs
    (by rw [equation_iff]; exact he)
  change F 0 u = r at hu
  change F 0 w = s at hw
  refine ⟨F,hu.symm ▸ hr,hw.symm ▸ hs,?_,?_,?_,?_⟩
  · rw [equation_iff]
    refine (show Function.Injective (F 0) from (F 0).injective) ?_
    simp only [WeierstrassCurve.map, map_add, map_pow, map_mul, AlgHom.commutes, hu, hw]
    exact he
  · rw [hu]
    exact hv
  · rw [hu,hw]
    exact ht
  · rw [hu,hw]
    exact hf

end Q484.Signed
