import Q484.Signed.SigmaBernardiAlgebraic
import Q484.Signed.SigmaSourceNorm
import Q484.Signed.SigmaRatNorm
import Q484.Height.BernardiSquare

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_bernardi_rational
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (hl : (l : K) ∈ F) (hk : ∀ T : f.ker, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (W : WeierstrassCurve.Affine ℤ)
    (log : K → K) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b) (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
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
      ∀ a b : ℚ, (W.map (Int.castRingHom ℚ)).Equation a b → sigmaPointX P = (a : K) →
      ∃ D : F, ‖(D : K)‖ = ‖(l : K) * z‖ ∧
        (D : K)^2 = R P * (Nat.sqrt a.den : K)^(2 * Fintype.card f.ker) ∧
        2 * log ((D : K) / S) =
          (Fintype.card f.ker : K) * (2 * log ((Nat.sqrt a.den : K) / s)) + (l : K) * μ * z^2 := by
  intro source target hsource htarget μ R
  obtain ⟨hμ,disc⟩ := sigma_bernardi_algebraic p F ha ha' f l hl hk h1 h3 h1' h3' log hexp A x y ev hw
  refine ⟨hμ,?_⟩
  filter_upwards [disc,sigma_source_norm p hsource h1 h3] with z hz hs
  intro nz P hp
  obtain ⟨ht,core⟩ := hz nz P hp
  refine ⟨ht,?_⟩
  intro S s a b eq hx
  obtain ⟨c,_,hc⟩ := Q484.Height.bernardi_square W eq
  have hd : (Nat.sqrt a.den : K)^2 = (a.den : K) := by
    rw [hc,pow_two c,Nat.sqrt_eq,Nat.cast_mul,pow_two]
  have hv := hs nz P hp
  rw [hx] at hv
  have hxF : sigmaPointX P ∈ F := by rw [hx]; simp
  have hcast : ((Nat.sqrt a.den : F) : K) = (Nat.sqrt a.den : K) := map_natCast F.subtype _
  have hnorm : ‖((Nat.sqrt a.den : F) : K)‖ = ‖z‖ := by
    simpa only [hcast] using sigma_rat_root_norm a hv.2 hd hv.1
  obtain ⟨D,hn,hD,hS,hR,h₀,h₁,h₂,den,sig,lg⟩ := core hxF (Nat.sqrt a.den : F) hnorm
  refine ⟨D,hn,?_,?_⟩
  · simpa only [hcast] using den
  · have h := cm_sigma_log log hm hD hS hR h₀ h₁ h₂ den sig lg
    rw [hcast] at h
    exact h

end Q484.Signed
