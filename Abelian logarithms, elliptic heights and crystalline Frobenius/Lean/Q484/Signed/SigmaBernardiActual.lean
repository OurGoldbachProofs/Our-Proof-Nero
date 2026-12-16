import Q484.Height.BernardiActualLie
import Q484.Signed.SigmaBernardiCurve

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical

local instance bernardiSourcePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)

set_option maxHeartbeats 5000000 in
theorem sigma_bernardi_actual (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (hadd : ∀ᶠ a : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      bernardiActualLog W p.val d (a.1+a.2) =
        bernardiActualLog W p.val d a.1 + bernardiActualLog W p.val d a.2)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g₀ : PowerSeries ℂ) (cg : constantCoeff g₀ = 1) (dg : constantCoeff (derivative g₀) = 0)
    (f₀ df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g₀) (f₀ z))
    (hd : ∀ z, SeriesValue z (derivative (X*g₀)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g₀))) e ∧
      complexChart.w z*(e*f₀ z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f₀ z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f₀ df z v q)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    [DecidableEq K] [IsAlgClosed K]
    {E' : WeierstrassCurve K} [((bernardiCurve W).map (algebraMap ℚ K)).IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : ((bernardiCurve W).map (algebraMap ℚ K)).a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (φ : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point →+ E'.toAffine.Point) [Fintype φ.ker] [DecidablePred (· ∈ φ.ker)]
    [DecidableEq ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (scale : Kˣ)
    (hl₀ : (scale : K) ∈ F) (hk : ∀ T : φ.ker, T ≠ 0 → sigmaPointX (T : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point) ∈ F)
    (h1 : ((bernardiCurve W).map (algebraMap ℚ K)).a₁ = 0) (h3 : ((bernardiCurve W).map (algebraMap ℚ K)).a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (A : TraceAtlas ((bernardiCurve W).map (algebraMap ℚ K)).toAffine) (x y : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (φ P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (φ P) true)
    (hw : sigmaInvariantForm K x y =
      (scale : K) • sigmaInvariantForm K (traceGenericX ((bernardiCurve W).map (algebraMap ℚ K)).toAffine) (traceGenericY ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)) :

    ∃ z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      Tendsto z (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) ∧
    ∃ f : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val], NormalizedLog p.val (RingHom.id ℚ_[p.val]) f ∧
    ∃ h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val],
    BernardiNormalized (bernardiHeight (bernardiLogValue f) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h ∧
    let source := (sigma_formal_chart_exists ((bernardiCurve W).map (algebraMap ℚ K)) h1 h3).choose
    let u := (algebraMap ℚ_[p.val] K).toAddMonoidHom.comp z
    let P₀ := bernardiShortPoint W hW K
    let target := (sigma_formal_chart_exists E' h1' h3').choose

    let htarget := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
    let μ := -(sigmaKernelConstant φ.ker (scale : K) source target / (2*(scale : K)))
    let R := fun P : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point => (scale : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset φ.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point))
    μ ∈ F ∧ ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ B, m • B ≠ 0 →
      ∃ D : F, (htarget.atPoint ((scale : K) * u (m • B)) (φ (P₀ (m • B))) ∧
        ‖(D : K)‖ = ‖(scale : K) * u (m • B)‖ ∧
        (D : K)^2 = R (P₀ (m • B)) * (Nat.sqrt (bernardiX (m • B)).den : K)^(2 * Fintype.card φ.ker)) ∧
        2 * bernardiUpperLog g ((D : K) / bernardiSum target ((scale : K) * u (m • B))) =
          (m : K)^2 * ((Fintype.card φ.ker : K) * algebraMap ℚ_[p.val] K (h B) + (scale : K) * μ * (u B)^2) := by
  obtain ⟨z,eq,hz,L,⟨f,hf',rfl⟩,h,hh,_⟩ := bernardi_actual_lie W p hW origin d hadd
    complexChart g₀ cg dg f₀ df hf hd curv fw
  obtain ⟨U,hu,hU⟩ := bernardi_neighborhood (bernardiActualPoint W p.val) eq
  obtain ⟨hl,hc⟩ := bernardi_actual_log W p.val d (origin p)
  refine ⟨z,eq,hz,f,hf',h,hh,?_⟩
  exact sigma_bernardi_curve W p.val hW (bernardiActualPoint W p.val) U hu
    (bernardiActualLog W p.val d) hl z hU hz
    (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)) hc K f g hf' hg
    (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d) hh F ha ha' φ scale hl₀ hk h1 h3 h1' h3' A x y ev hw

end Q484.Signed
