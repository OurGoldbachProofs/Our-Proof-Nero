import Q484.Signed.SigmaBernardiGlobal
import Q484.Signed.SigmaUpperLog
import Q484.Signed.BernardiSourceGlobal

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries

variable (W : WeierstrassCurve.Affine ℤ)

set_option maxHeartbeats 4000000 in
theorem sigma_bernardi_curve (p : ℕ) [Fact p.Prime] (hW : W.Δ ≠ 0)
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ G)
    (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (l : G → ℚ_[p]) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (hzEq : ∀ A, loc A ∈ U → z A = l (loc A))
    (hz : Tendsto z (comap loc (𝓝 0)) (𝓝 0))
    (localChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    (chart : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        localChart.t (l (loc A))*b = -(bernardiX A : ℚ_[p]) ∧
        localChart.w (l (loc A))*b = -1)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (g : Kˣ →* Multiplicative K)
    (hf : NormalizedLog p (RingHom.id ℚ_[p]) f) (hg : NormalizedLog p (RingHom.id K) g)
    {P : PowerSeries ℚ_[p]}
    (dp : SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) P)
    {h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p]}
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue f) bernardiX
      (fun B => bernardiSum P (z B))) h)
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
    let source := (sigma_formal_chart_exists ((bernardiCurve W).map (algebraMap ℚ K)) h1 h3).choose
    let u := (algebraMap ℚ_[p] K).toAddMonoidHom.comp z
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
          (m : K)^2 * ((Fintype.card φ.ker : K) * algebraMap ℚ_[p] K (h B) + (scale : K) * μ * (u B)^2) := by
  let d := Classical.choice (sigma_formal_chart_exists ((bernardiCurve W).map (algebraMap ℚ K)) h1 h3).choose_spec
  obtain ⟨hx,ht,hb,hc⟩ := bernardi_source_global W p hW loc U hu l hl z hzEq hz localChart chart K d f g hf hg dp hh
  exact sigma_bernardi_global p F ha ha' φ scale hl₀ hk h1 h3 h1' h3' W
    (bernardiUpperLog g) (bernardiUpperLog_mul g) (bernardiUpperLog_exp p g hg)
    loc ((algebraMap ℚ_[p] K).toAddMonoidHom.comp z) (bernardiShortPoint W hW K)
    hx ht (fun B => algebraMap ℚ_[p] K (h B)) A x y ev hw hb hc

end Q484.Signed
