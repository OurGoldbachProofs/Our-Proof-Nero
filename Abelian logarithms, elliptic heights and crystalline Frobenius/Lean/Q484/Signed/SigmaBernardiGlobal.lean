import Q484.Signed.SigmaBernardiRational
import Q484.Signed.BernardiCMMultiple
import Q484.Height.BernardiCoordinates

namespace Q484.Signed
open Q484.Height PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_bernardi_global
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
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ M)
    (u : (W.map (Int.castRingHom ℚ)).Point →+ K)
    (P : (W.map (Int.castRingHom ℚ)).Point → E.toAffine.Point)
    (hx : ∀ B, B ≠ 0 → sigmaPointX (P B) = (bernardiX B : K))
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
    let R := fun P : E.toAffine.Point => (l : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))
    BernardiNormalized (bernardiHeight log bernardiX (fun B => bernardiSum source (u B))) h →
    (∀ᶠ B in comap loc (𝓝 0), B ≠ 0 → u B ≠ 0 ∧ hsource.atPoint (u B) (P B)) →
    μ ∈ F ∧ ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ B, m • B ≠ 0 →
      ∃ D : F, (htarget.atPoint ((l : K) * u (m • B)) (f (P (m • B))) ∧
        ‖(D : K)‖ = ‖(l : K) * u (m • B)‖ ∧
        (D : K)^2 = R (P (m • B)) * (Nat.sqrt (bernardiX (m • B)).den : K)^(2 * Fintype.card f.ker)) ∧
        2 * log ((D : K) / bernardiSum target ((l : K) * u (m • B))) =
          (m : K)^2 * ((Fintype.card f.ker : K) * h B + (l : K) * μ * (u B)^2) := by
  intro source target hsource htarget μ R hh chart
  obtain ⟨hμ,disc⟩ := sigma_bernardi_rational p F ha ha' f l hl hk h1 h3 h1' h3' W log hm hexp A x y ev hw
  refine ⟨hμ,?_⟩
  refine bernardi_cm_multiple loc log bernardiX (fun B => bernardiSum source (u B)) h hh u
    (l : K) μ (Fintype.card f.ker)
    (fun B (D : F) => 2 * log ((D : K) / bernardiSum target ((l : K) * u B)))
    (fun B (D : F) => htarget.atPoint ((l : K) * u B) (f (P B)) ∧
      ‖(D : K)‖ = ‖(l : K) * u B‖ ∧
      (D : K)^2 = R (P B) * (Nat.sqrt (bernardiX B).den : K)^(2 * Fintype.card f.ker)) ?_
  filter_upwards [chart,hu.eventually disc] with B hc hd hn
  obtain ⟨ht,core⟩ := hd (hc hn).1 _ (hc hn).2
  have eq : (W.map (Int.castRingHom ℚ)).Equation (bernardiX B) (bernardiY B) := by
    cases B with
    | zero => exact (hn rfl).elim
    | some a b e => exact e.1
  obtain ⟨D,norm,den,value⟩ := core _ _ eq (hx B hn)
  exact ⟨D,⟨ht,norm,den⟩,value⟩

end Q484.Signed
