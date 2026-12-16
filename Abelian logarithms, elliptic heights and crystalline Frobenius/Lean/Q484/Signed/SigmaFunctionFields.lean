import Q484.Signed.SigmaGeometricChords
import Q484.Signed.SigmaCanonical
import Q484.Signed.SigmaTranslatePull
import Q484.Signed.SigmaCoordinateField

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_isogeny_of_function_fields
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
    (hω : KaehlerDifferential.map K K E'.toAffine.FunctionField E.toAffine.FunctionField
      (sigmaInvariantForm K (traceGenericX E'.toAffine) (traceGenericY E'.toAffine)) =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine))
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
  classical
  obtain ⟨ox,oy,eq,hx,ht,chart⟩ := sigmaCanonical_spec h1 h3 hsource
  obtain ⟨ox',_,_,hx',_,chart'⟩ := sigmaCanonical_spec h1' h3' htarget
  let j := IsScalarTower.toAlgHom K E'.toAffine.FunctionField E.toAffine.FunctionField
  have pull := sigma_geometric_pull A B (sigmaCanonical h1 h3 hsource)
    (sigmaCanonical h1' h3' htarget) ox ox' (fun a b h => (chart a b h).1)
    (fun a b h => (chart' a b h).1) f j
    (ev.mono (fun P h => h _ (Set.mem_insert _ _)))
    (ev.mono (fun P h => h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    l (pull0 _ (by simp)) (pull0 _ (by simp))
  rw [equation_iff] at eq
  exact sigma_isogeny_of_chords p f (sigmaCanonical h1 h3 hsource)
    (sigmaCanonical h1' h3' htarget) (traceGenericX E.toAffine) (traceGenericY E.toAffine)
    (traceGenericX E'.toAffine) l source target h1 h3 h1' h3' hsource htarget
    ox oy eq (sigma_function_field_gen E.toAffine) hx hx'
    (fun a b h => (chart a b h).2) (fun a b h => (chart' a b h).2.1)
    (fun P => pull P (traceGenericX E'.toAffine)) ht (fun a b h => (chart a b h).1)
    (traceGenericY E'.toAffine) hω hmap

end Q484.Signed

