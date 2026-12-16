import Q484.Signed.SigmaInvariantFields
import Q484.Signed.SigmaGeometricLogActual

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_invariant_log_actual
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    let source := (sigma_formal_chart_exists E h1 h3).choose
    let target := (sigma_formal_chart_exists E' h1' h3').choose
    ∀ (a b : K) (h : E.toAffine.Nonsingular a b), Point.some a b h ∉ f.ker →
    -2 * (l : K)^2 * sigmaPointX (f (Point.some a b h)) + 2 * (Fintype.card f.ker : K) * a -
      (∑ T ∈ (Finset.univ : Finset f.ker).erase 0,
        let t := sigmaPointX (T : E.toAffine.Point)
        (2 * (3*a^2 + 2*E.a₂*a + E.a₄) * (a - t) - 4*b^2)/(a - t)^2) =
      sigmaKernelConstant f.ker (l : K) source target := by
  intro source target
  let hsource := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
  let htarget := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  have oy := sigma_rational_pole f l h1 h3 h1' h3' hsource A x y ev hw
  let G := sigmaCanonical h1 h3 hsource 0
  have ny : G y ≠ 0 := by
    change (G y).order < 0 at oy
    intro he
    rw [he,HahnSeries.order_zero] at oy
    omega
  have ow : 0 < (-1 / G y).order := by
    have h := HahnSeries.order_mul (div_ne_zero (neg_ne_zero.mpr one_ne_zero) ny) ny
    rw [div_mul_cancel₀ _ ny,HahnSeries.order_neg,HahnSeries.order_one] at h
    change (G y).order < 0 at oy
    omega
  have he := sigma_short_rational A f x y G h1' h3' ev
  have hx := sigma_origin_pull_dx h1 h3 hsource x y l (fun e => ny (by rw [e,map_zero])) hw
  have ot := sigma_parameter_order (G x) (G y) l oy hx
  have hy := sigma_origin_pull_dy E' (l : K) (G x) (G y) ny he hx
  obtain ⟨dt,dw⟩ := sigma_pull_ode E' (l : K) (G x) (G y) ny he hx hy
  have et := sigma_lift_ode E' htarget l (-(G x) / G y) (-1 / G y) ot ow dt dw
  obtain ⟨px,py⟩ := sigma_parameter_pull f l source target h1 h3 h1' h3'
    hsource htarget A x y ev oy et
  obtain ⟨ox,ov,eq,ex,ht,chart⟩ := sigmaCanonical_spec h1 h3 hsource
  obtain ⟨ox',_,_,ex',_,chart'⟩ := sigmaCanonical_spec h1' h3' htarget
  obtain ⟨pull,_,_,hall⟩ := sigma_rational_pull A (sigmaCanonical h1 h3 hsource)
    (sigmaCanonical h1' h3' htarget) ox ox' (fun i j h => (chart i j h).1)
    (fun i j h => (chart' i j h).1) f x y ev l px py
  letI := pull.toAlgebra
  letI : IsScalarTower K E'.toAffine.FunctionField E.toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (pull.commutes a).symm
  rw [equation_iff] at eq
  have gen := sigma_function_field_gen E.toAffine
  obtain ⟨δ,_,dx,dy⟩ := sigma_kahler_generator E G (traceGenericX E.toAffine)
    (traceGenericY E.toAffine) h1 h3 ox ov eq gen
  have hder (q : E.toAffine.Point) :=
    sigma_chart_derivatives (sigmaLaurentD K) sigmaLaurentD_series E h1 h3
      hsource (sigmaCanonical h1 h3 hsource) (traceGenericX E.toAffine)
      (traceGenericY E.toAffine) ox ov eq ex ht (fun a b h => (chart a b h).1) q
  exact sigma_geometric_log_actual f (sigmaCanonical h1 h3 hsource)
    (sigmaCanonical h1' h3' htarget) (traceGenericX E.toAffine) (traceGenericY E.toAffine)
    (traceGenericX E'.toAffine) l source target h1 h3 h1' h3' hsource htarget
    ox ov eq gen ex ex' (fun a b h => (chart a b h).2) (fun a b h => (chart' a b h).2.1)
    (fun P => hall P (traceGenericX E'.toAffine)) δ dx dy
    (fun q => sigma_chart_coefficients (sigmaCanonical h1 h3 hsource q) δ
      (traceGenericX E.toAffine) (traceGenericY E.toAffine) E.a₂ E.a₄ gen dx dy
      (hder q).1 (hder q).2)

end Q484.Signed

