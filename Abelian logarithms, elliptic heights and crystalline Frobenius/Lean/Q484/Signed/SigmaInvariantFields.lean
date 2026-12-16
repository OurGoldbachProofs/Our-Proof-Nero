import Q484.Signed.SigmaRationalPole
import Q484.Signed.SigmaParameterOrder
import Q484.Signed.SigmaOriginPullDY
import Q484.Signed.SigmaLiftODE
import Q484.Signed.SigmaSubfield

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_of_invariant_form
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (hl : (l : K) ∈ F) (hk : ∀ T : f.ker, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    let source := (sigma_formal_chart_exists E h1 h3).choose
    let target := (sigma_formal_chart_exists E' h1' h3').choose
    let hsource := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
    let htarget := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    μ ∈ F ∧ sigmaDifferentialClass (sigmaInvariantForm K x y) x =
      ((Fintype.card f.ker : K) / (l : K)) • sigmaDifferentialClass (sigmaInvariantForm K (traceGenericX E.toAffine)
        (traceGenericY E.toAffine)) (traceGenericX E.toAffine) +
      μ • sigmaDifferentialClass (sigmaInvariantForm K (traceGenericX E.toAffine)
        (traceGenericY E.toAffine)) 1 ∧
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint ((l : K) * z) Q ∧ ∃ S s : K,
      SeriesValue ((l : K) * z) (bernardiSeries target) S ∧ SeriesValue z (bernardiSeries source) s ∧
      ‖S - (l : K) * z‖ < ‖(l : K) * z‖ ∧ ‖s - z‖ < ‖z‖ ∧
      S ^ 2 = ((l : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card f.ker) *
        NormedSpace.exp (-(l : K) * μ * z ^ 2) ∧
      ‖NormedSpace.exp (-(l : K) * μ * z ^ 2) - 1‖ < 1 := by
  intro source target hsource htarget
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
  exact sigma_isogeny_over_subfield p F ha ha' f l hl hk h1 h3 h1' h3' A x y ev oy et

end Q484.Signed
