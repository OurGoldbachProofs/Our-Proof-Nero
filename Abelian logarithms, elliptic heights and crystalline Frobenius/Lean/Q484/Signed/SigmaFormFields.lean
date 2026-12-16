import Q484.Signed.SigmaFunctionFields
import Q484.Signed.SigmaKahlerPull
namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_of_form_fields
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Infinite E.toAffine.Point] [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [Algebra E'.toAffine.FunctionField E.toAffine.FunctionField]
    [IsScalarTower K E'.toAffine.FunctionField E.toAffine.FunctionField]
    (l : Kˣ)
    (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (A : TraceAtlas E.toAffine) (B : TraceAtlas E'.toAffine)
    (ev : ∀ᶠ P in cofinite, ∀ z ∈ ({traceGenericX E'.toAffine,traceGenericY E'.toAffine} :
      Set E'.toAffine.FunctionField), (A.F P (algebraMap E'.toAffine.FunctionField
        E.toAffine.FunctionField z)).coeff 0 = (B.F (f P) z).coeff 0)
    (pull0 : ∀ z ∈ ({traceGenericX E'.toAffine,traceGenericY E'.toAffine} :
      Set E'.toAffine.FunctionField), sigmaCanonical h1 h3 hsource 0
        (algebraMap E'.toAffine.FunctionField E.toAffine.FunctionField z) =
        sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 z))
    (hmap : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P)) :
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    formsRestrict K E'.toAffine.FunctionField E.toAffine.FunctionField
      (sigmaDifferentialClass (sigmaInvariantForm K (traceGenericX E'.toAffine)
        (traceGenericY E'.toAffine)) (traceGenericX E'.toAffine)) =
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
  have hw := sigma_canonical_form_pull h1 h3 h1' h3' hsource htarget l pull0
  exact sigma_isogeny_of_function_fields p f l source target h1 h3 h1' h3' hsource htarget
    A B ev pull0 hw hmap

end Q484.Signed
