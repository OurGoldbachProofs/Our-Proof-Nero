import Q484.Signed.SigmaBernardiShort
import Q484.Signed.SigmaPullAlgebraic
import Q484.Signed.SigmaKernelDescent
import Q484.Signed.SigmaBernardiActual
import Q484.Height.BernardiActualExp

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical

local instance bernardiMorphismPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ)

set_option maxHeartbeats 9000000 in
theorem sigma_bernardi_morphism (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (haddExp : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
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
    (F : Subfield K) [IsAlgClosed F] (ha' : E'.a₂ ∈ F)
    (φ : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point →+ E'.toAffine.Point) [Fintype φ.ker] [DecidablePred (· ∈ φ.ker)]
    [DecidableEq ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (x y : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField)
    (ev :
      let A := Classical.choice (trace_atlas ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)
      ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (φ P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (φ P) true) :
    letI := Algebra.compHom ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField
      (algebraMap F K)
    let H := IntermediateField.adjoin F
      ({traceGenericX ((bernardiCurve W).map (algebraMap ℚ K)).toAffine,
        traceGenericY ((bernardiCurve W).map (algebraMap ℚ K)).toAffine} :
        Set ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField)
    x ∈ H → y ∈ H → ∃ scale : Kˣ, (scale : K) ∈ F ∧
      sigmaInvariantForm K x y = (scale : K) • sigmaInvariantForm K
        (traceGenericX ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)
        (traceGenericY ((bernardiCurve W).map (algebraMap ℚ K)).toAffine) ∧
    ∃ (P : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) P)
      (z : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      Tendsto z (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) ∧
    ∃ f : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val], NormalizedLog p.val (RingHom.id ℚ_[p.val]) f ∧
    ∃ h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val],
    BernardiNormalized (bernardiHeight (bernardiLogValue f) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h ∧
    let h1 : ((bernardiCurve W).map (algebraMap ℚ K)).a₁ = 0 := by simp [bernardiCurve,WeierstrassCurve.map]
    let h3 : ((bernardiCurve W).map (algebraMap ℚ K)).a₃ = 0 := by simp [bernardiCurve,WeierstrassCurve.map]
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
  intro H hx hy
  let E := (bernardiCurve W).map (algebraMap ℚ K)
  have h1 : E.a₁ = 0 := by simp [E,bernardiCurve,WeierstrassCurve.map]
  have h3 : E.a₃ = 0 := by simp [E,bernardiCurve,WeierstrassCurve.map]
  have h2 : E.a₂ ∈ F := SubfieldClass.ratCast_mem F (bernardiCurve W).a₂
  have h4 : E.a₄ ∈ F := SubfieldClass.ratCast_mem F (bernardiCurve W).a₄
  have h6 : E.a₆ ∈ F := SubfieldClass.ratCast_mem F (bernardiCurve W).a₆
  let d := Classical.choice (sigma_formal_chart_exists E h1 h3).choose_spec
  let d' := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  obtain ⟨scale,hscale,hw⟩ := sigma_pull_algebraic φ h1 h3 h1' h3' d d'
    (Classical.choice (trace_atlas E.toAffine)) x y ev F h2 h4 h6 hx hy
  exact ⟨scale,hscale,hw,sigma_bernardi_short W p hW lift e he haddExp a ht
    complexChart g₀ cg dg f₀ df hf hd curv fw K g hg F ha' φ scale hscale h1' h3' x y ev hw⟩

end Q484.Signed