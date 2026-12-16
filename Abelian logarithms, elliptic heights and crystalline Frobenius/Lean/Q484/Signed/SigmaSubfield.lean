import Q484.Signed.SigmaParameterFields
import Q484.Signed.SigmaKernelField
import Q484.Signed.SigmaChartConstant

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_over_subfield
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
    :
    let source := (sigma_formal_chart_exists E h1 h3).choose
    let target := (sigma_formal_chart_exists E' h1' h3').choose
    let hsource := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
    let htarget := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
    (sigmaCanonical h1 h3 hsource 0 y).order < 0 →
    -(sigmaCanonical h1 h3 hsource 0 x) / sigmaCanonical h1 h3 hsource 0 y =
      sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) htarget.t) →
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
  intro source target hsource htarget oy et
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  have h3F : (3 : K) ∈ F := by simp
  have hs : constantCoeff source ∈ F := by
    rw [hsource.constant]
    exact F.div_mem (F.neg_mem ha) h3F
  have ht : constantCoeff target ∈ F := by
    rw [htarget.constant]
    exact F.div_mem (F.neg_mem ha') h3F
  exact ⟨sigma_kernel_coefficient_mem f.ker F l source target hl hs ht hk,
    sigma_isogeny_of_parameter p f l source target h1 h3 h1' h3' hsource htarget A x y ev oy et⟩

end Q484.Signed
