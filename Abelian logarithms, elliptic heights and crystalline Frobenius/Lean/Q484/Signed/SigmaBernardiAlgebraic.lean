import Q484.Signed.CMPointData
import Q484.Signed.SigmaInvariantFields
import Q484.Signed.SigmaResidualData
import Q484.Height.BernardiDisc

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 3600000 in
theorem sigma_bernardi_algebraic
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (ha : E.a₂ ∈ F) (ha' : E'.a₂ ∈ F)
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
      sigmaPointX P ∈ F → ∀ d : F, ‖(d : K)‖ = ‖z‖ →
      ∃ D : F, ‖(D : K)‖ = ‖(l : K) * z‖ ∧
        (D : K) ≠ 0 ∧ S ≠ 0 ∧ R P ≠ 0 ∧ (d : K) ≠ 0 ∧ s ≠ 0 ∧ e ≠ 0 ∧
        (D : K)^2 = R P * (d : K)^(2 * Fintype.card f.ker) ∧
        S^2 = R P * s^(2 * Fintype.card f.ker) * e ∧ log e = -(l : K) * μ * z ^ 2 := by
  intro source target hsource htarget μ R
  obtain ⟨hμ,_,disc⟩ := sigma_isogeny_of_invariant_form p F ha ha' f l hl hk h1 h3 h1' h3' A x y ev hw
  refine ⟨hμ,?_⟩
  filter_upwards [disc,sigma_residual_data log hexp (l : K) μ (Fintype.card f.ker)] with z hz he
  intro nz P hp
  obtain ⟨Q,rfl,ht,S,s,vs,vt,hS,hs,sig,hex⟩ := hz nz P hp
  refine ⟨ht,?_⟩
  intro _ _ _ hP d hd
  have hr : R P ∈ F := by
    apply F.mul_mem (F.pow_mem hl _)
    exact F.prod_mem (fun T ht => F.sub_mem hP (hk T (Finset.mem_erase.mp ht).1))
  have h₁ : Q484.Height.bernardiSum target ((l : K) * z) = S := vs.1.tsum_eq
  have h₂ : Q484.Height.bernardiSum source z = s := vt.1.tsum_eq
  have hlz := (he S s (R P) hS hs sig hex).2.2.2.2.2
  have nd : (d : K) ≠ 0 := norm_pos_iff.mp (hd.symm ▸ norm_pos_iff.mpr nz)
  have h := cm_point_data F.subtype ⟨R P,hr⟩ d log sig hex
    ((sigma_disc_norm hs).trans hd.symm) hS nd hlz
  rw [← h₁, ← h₂] at h
  exact h

end Q484.Signed
