import Q484.Signed.SigmaPullAlgebraic
import Q484.Signed.SigmaKernelDescent
import Q484.Signed.SigmaInvariantFields

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_of_rational_morphism
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true):
    letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
    let H := IntermediateField.adjoin F ({traceGenericX E.toAffine, traceGenericY E.toAffine} :
      Set E.toAffine.FunctionField)
    x ∈ H → y ∈ H → ∃ l : Kˣ, (l : K) ∈ F ∧
      sigmaInvariantForm K x y =
        (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine) ∧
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
  intro H hx hy
  let d := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
  let d' := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  obtain ⟨l,hl,hw⟩ := sigma_pull_algebraic f h1 h3 h1' h3' d d' A x y ev F ha h4 h6 hx hy
  have hk := sigma_kernel_descent_of_coeffs E.toAffine F f h1 h3 ha h4 h6
  exact ⟨l,hl,hw,sigma_isogeny_of_invariant_form p F ha ha' f l hl hk h1 h3 h1' h3' A x y ev hw⟩

end Q484.Signed
