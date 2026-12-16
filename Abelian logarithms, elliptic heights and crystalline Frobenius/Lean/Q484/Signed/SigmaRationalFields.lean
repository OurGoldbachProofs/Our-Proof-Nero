import Q484.Signed.SigmaGermImage
import Q484.Signed.SigmaGermOrigin
import Q484.Signed.SigmaFormFields
import Q484.Signed.SigmaRationalPull

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_of_rational_coordinates
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Infinite E.toAffine.Point]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ)
    (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hx : sigmaCanonical h1 h3 hsource 0 x =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericX E'.toAffine)))
    (hy : sigmaCanonical h1 h3 hsource 0 y =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericY E'.toAffine)))
    :
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    sigmaDifferentialClass (sigmaInvariantForm K x y) x =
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
  classical
  have hmap := sigma_germ_image p f l source target h1 h3 h1' h3' hsource htarget A x y ev hx hy
    (by
      obtain ⟨a,b,_,c,d,_⟩ := sigmaCanonical_spec h1 h3 hsource
      exact sigma_germ_origin p E hsource _ _ a b c d)
    (by
      obtain ⟨a,b,_,c,d,_⟩ := sigmaCanonical_spec h1' h3' htarget
      exact sigma_germ_origin p E' htarget _ _ a b c d)
  obtain ⟨ox,_,_,_,_,chart⟩ := sigmaCanonical_spec h1 h3 hsource
  obtain ⟨ox',_,_,hx',_,chart'⟩ := sigmaCanonical_spec h1' h3' htarget
  obtain ⟨pull,ex,ey,all⟩ := sigma_rational_pull A (sigmaCanonical h1 h3 hsource)
    (sigmaCanonical h1' h3' htarget) ox ox' (fun i j h => (chart i j h).1)
    (fun i j h => (chart' i j h).1) f x y ev l hx hy
  letI := pull.toAlgebra
  letI : IsScalarTower K E'.toAffine.FunctionField E.toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => (pull.commutes a).symm
  obtain ⟨B⟩ := trace_atlas E'.toAffine
  have eX : algebraMap E'.toAffine.FunctionField E.toAffine.FunctionField
      (traceGenericX E'.toAffine) = x := ex
  have eY : algebraMap E'.toAffine.FunctionField E.toAffine.FunctionField
      (traceGenericY E'.toAffine) = y := ey
  have hw : KaehlerDifferential.map K K E'.toAffine.FunctionField E.toAffine.FunctionField
      (sigmaInvariantForm K (traceGenericX E'.toAffine) (traceGenericY E'.toAffine)) =
      sigmaInvariantForm K x y := by
    unfold sigmaInvariantForm
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E.toAffine.FunctionField,
      map_inv₀, map_mul, map_ofNat, eX, eY]
  have ev' : ∀ᶠ P in cofinite, ∀ z ∈ ({traceGenericX E'.toAffine,traceGenericY E'.toAffine} :
      Set E'.toAffine.FunctionField), (A.F P (algebraMap E'.toAffine.FunctionField
        E.toAffine.FunctionField z)).coeff 0 = (B.F (f P) z).coeff 0 := by
    filter_upwards [ev,(trace_kernel_cofinite f).eventually (trace_atlas_eval B)] with P h k
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [eX,h.1,k.1]
    · obtain rfl := Set.mem_singleton_iff.mp hz
      rw [eY,h.2,k.2]
  obtain ⟨hclass, hdisc⟩ := sigma_isogeny_of_form_fields p f l source target h1 h3 h1' h3'
    hsource htarget A B ev' (fun z _ => all 0 z |>.trans (by rw [map_zero])) hmap
  change (LinearMap.range (D K E.toAffine.FunctionField).toLinearMap).mkQ
      (KaehlerDifferential.map K K E'.toAffine.FunctionField E.toAffine.FunctionField
        (traceGenericX E'.toAffine • sigmaInvariantForm K (traceGenericX E'.toAffine)
          (traceGenericY E'.toAffine))) = _ at hclass
  rw [map_smul,hw,← algebraMap_smul E.toAffine.FunctionField,eX] at hclass
  exact ⟨hclass,hdisc⟩

end Q484.Signed
