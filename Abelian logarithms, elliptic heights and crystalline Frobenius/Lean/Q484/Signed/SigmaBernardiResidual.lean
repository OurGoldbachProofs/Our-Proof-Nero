import Q484.Signed.SigmaInvariantFields
import Q484.Signed.SigmaResidualData
import Q484.Height.BernardiDisc

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_bernardi_residual
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (hl : (l : K) ∈ F) (hk : ∀ T : f.ker, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (log : K → K) (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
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
    let R := fun P : E.toAffine.Point => (l : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))
    μ ∈ F ∧ ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P) ∧
      let S := Q484.Height.bernardiSum target ((l : K) * z)
      let s := Q484.Height.bernardiSum source z
      let e := NormedSpace.exp (-(l : K) * μ * z ^ 2)
      ∀ D d : K, d ≠ 0 → D^2 = R P * d^(2 * Fintype.card f.ker) →
        D ≠ 0 ∧ S ≠ 0 ∧ R P ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
        D^2 = R P * d^(2 * Fintype.card f.ker) ∧
        S^2 = R P * s^(2 * Fintype.card f.ker) * e ∧ log e = -(l : K) * μ * z ^ 2 := by
  intro source target hsource htarget μ R
  obtain ⟨hμ,_,disc⟩ := sigma_isogeny_of_invariant_form p F ha ha' f l hl hk h1 h3 h1' h3' A x y ev hw
  refine ⟨hμ,?_⟩
  have core := sigma_residual_of_series log hexp (l : K) μ (Fintype.card f.ker)
    hsource.atPoint htarget.atPoint f R (bernardiSeries source) (bernardiSeries target) disc
  filter_upwards [core] with z hz
  intro nz P hp
  obtain ⟨ht,S,s,e,vs,vt,rfl,hs⟩ := hz nz P hp
  refine ⟨ht,?_⟩
  intro _ _ _ D d hd den
  have hS : Q484.Height.bernardiSum target ((l : K) * z) = S := vs.1.tsum_eq
  have hT : Q484.Height.bernardiSum source z = s := vt.1.tsum_eq
  simpa only [← hS, ← hT] using sigma_residual_den hd den hs

end Q484.Signed
