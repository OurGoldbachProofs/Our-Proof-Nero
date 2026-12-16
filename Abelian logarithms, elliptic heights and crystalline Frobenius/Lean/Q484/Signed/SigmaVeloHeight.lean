import Q484.Signed.SigmaBernardiGlobal
import Q484.Signed.SigmaInvariantVelo
import Q484.Signed.CMVeloPullback
import Q484.Signed.CMVeloLogScale

namespace Q484.Signed
open Q484.Height PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential
open scoped Classical
local instance cmSigmaPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

set_option maxHeartbeats 3600000 in
theorem sigma_velo_height
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (hl : (l : K) ∈ F) (hk : ∀ T : f.ker, T ≠ 0 → sigmaPointX (T : E.toAffine.Point) ∈ F)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

    (W V : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

    (log : K → K) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b) (hexp : ∀ᶠ u : K in 𝓝 0, log (NormedSpace.exp u) = u)
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ M)
    (u : (W.map (Int.castRingHom ℚ)).Point →+ K)
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (loc' : (V.map (Int.castRingHom ℚ)).Point →+ N)
    (v : (V.map (Int.castRingHom ℚ)).Point →+ K)
    (hv : Tendsto v (comap loc' (𝓝 0)) (𝓝 0))
    (g : (V.map (Int.castRingHom ℚ)).Point → K)
    (f₀ : (W.map (Int.castRingHom ℚ)).Point →+ (V.map (Int.castRingHom ℚ)).Point)
    (i : (W.map (Int.castRingHom ℚ)).Point →+ E.toAffine.Point)
    (j : (V.map (Int.castRingHom ℚ)).Point →+ E'.toAffine.Point)
    (hi : Function.Injective i)
    (xi : ∀ A, sigmaPointX (i A) = (bernardiX A : K))
    (xj : ∀ A, sigmaPointX (j A) = (bernardiX A : K))
    (comm : ∀ A, f (i A) = j (f₀ A))
    (hu : Tendsto u (comap loc (𝓝 0)) (𝓝 0))
    (h : (W.map (Int.castRingHom ℚ)).Point → K)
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
    BernardiNormalized (bernardiHeight log bernardiX (fun B => bernardiSum source (u B))) h →
    BernardiNormalized (bernardiHeight log bernardiX (fun B => bernardiSum target (v B))) g →
    (∀ᶠ B in comap loc (𝓝 0), B ≠ 0 → u B ≠ 0 ∧ hsource.atPoint (u B) (i B)) →
    (∀ᶠ B in comap loc' (𝓝 0), B ≠ 0 → v B ≠ 0 ∧ htarget.atPoint (v B) (j B)) →
    μ ∈ F ∧ ∀ P, v (f₀ P) = (l : K) * u P ∧
      g (f₀ P) = (Fintype.card f.ker : K)*h P + (l : K)*μ*(u P)^2 := by
  intro source target hsource htarget μ hh hg chart chart'
  have xy := sigma_invariant_velo f l h1 h3 h1' h3' A x y ev hw
  obtain ⟨hμ,n,hn,hpull⟩ := sigma_bernardi_global p F ha ha' f l hl hk h1 h3 h1' h3'
    W log hm hexp loc u i (fun B _ => xi B) hu h A x y ev hw hh chart
  have scale : ∀ P, v (f₀ P) = (l : K) * u P := by
    apply cm_velo_log_scale p hsource htarget loc loc' u v i j f f₀ comm (l : K) hu hv chart chart'
    obtain ⟨_,disc⟩ := sigma_bernardi_rational p F ha ha' f l hl hk h1 h3 h1' h3'
      W log hm hexp A x y ev hw
    filter_upwards [disc] with z hz nz P hp
    exact (hz nz P hp).1
  refine ⟨hμ, fun P => ⟨scale P,?_⟩⟩
  refine cm_velo_pullback W V origin h1 h3 f₀ f i j hi xi xj comm
    (veloConstant f.ker (sigmaKernelConstant f.ker (l : K) source target))
    (l : K) l.ne_zero xy log hm μ (bernardiSum target) u v h g hh.1 hg scale ?_ P
  refine ⟨n,hn,?_⟩
  intro m hd Q hQ
  obtain ⟨D,⟨_,_,sq⟩,value⟩ := hpull m hd Q hQ
  exact ⟨D,sq,value⟩

end Q484.Signed
