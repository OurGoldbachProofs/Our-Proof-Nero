import Q484.FourierCut.ProjectiveRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

theorem lift_complex_section
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (L : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (U : (ambientBase E.total ℂ).left.Opens) (s : Γ((ambientBase E.total ℂ).left, U))
    (x : Fin d → ℂ)
    (hx : pointSupport _ (ambientBasePoint (b + exp (t.symm (L x))).toMul) ∈ U) :
    ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (b + exp (t.symm (L y))).toMul) ∈ U,
        f y =
          sectionValue U s (ambientBasePoint (b + exp (t.symm (L y))).toMul).left hy := by
  obtain ⟨f,ha,hf⟩ := translated_section hexp t U s _ hx
  let g := fun z : Fin d → ℂ ↦ L (z - x)
  have hdiff : AnalyticAt ℂ (fun z : Fin d → ℂ ↦ z - x) x :=
    (show AnalyticAt ℂ id x from analyticAt_id).sub
      (show AnalyticAt ℂ (fun _ : Fin d → ℂ ↦ x) x from analyticAt_const)
  have hg : AnalyticAt ℂ g x :=
    (L.analyticAt (x - x)).comp (f := fun z ↦ z - x) hdiff
  have hzero : g x = 0 := by simp [g]
  have ht : Tendsto g (𝓝 x) (𝓝 0) := by
    rw [← hzero]
    exact hg.continuousAt.tendsto
  refine ⟨f ∘ g, (show AnalyticAt ℂ f (g x) by rw [hzero]; exact ha).comp hg, ?_⟩
  filter_upwards [ht.eventually hf] with y hy
  have eq : exp (t.symm (L x)) + exp (t.symm (g y)) =
      exp (t.symm (L y)) := by
    unfold g
    rw [map_sub, map_sub, ← map_add, add_comm, sub_add_cancel]
  rw [add_assoc, eq] at hy
  exact hy


variable {Idx : Type} [Fintype Idx]
theorem lift_projective_real
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (L : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (hL : Function.Surjective L)
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥) (b : fieldRows E.total ℂ) :
    ∃ x, projectiveNorm (projectPoint E e (b + exp (t.symm (L (complexify x))))) i ≠ 0 := by
  let P := fun y : Fin d → ℂ =>
    inChart (projectPoint E e (b + exp (t.symm (L y)))) i
  have hne : ∃ y, P y := by
    obtain ⟨p,hp⟩ := projective_witness E e i hi
    obtain ⟨z,hz⟩ := hs (p - b)
    obtain ⟨y,hy⟩ := hL (t z)
    exact ⟨y,by unfold P; rw [hy, LinearEquiv.symm_apply_apply,hz, add_comm b, sub_add_cancel]; exact hp⟩
  have hloc : ∀ x, ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ↔ P y := by
    intro x
    obtain ⟨j,hj⟩ := project_chart (projectPoint E e (b + exp (t.symm (L x))))
    obtain ⟨V,z,hm,hz⟩ := projective_pull E e j
    obtain ⟨f,hf,he⟩ := lift_complex_section hexp t L b V (z i) x ((hm _).mpr hj)
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with y hy
    obtain ⟨hp,hval⟩ := hy
    have h := (hm _).mp hp
    rw [hval, hz _ hp h i]
    exact affineCoord_ne _ j h i
  obtain ⟨x,hx⟩ := real_witness P hloc hne
  exact ⟨x, (projectiveNorm_ne _ i).mpr hx⟩


theorem lift_projective_local
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (L : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (b : fieldRows E.total ℂ) :
    ∀ x : Fin d → ℝ,
      ∃ (m : (Fin d → ℝ) → ℝ) (h : (Fin d → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h (complexify x) ∧
      ∀ᶠ y in 𝓝 x, projectiveNorm (projectPoint E e (b + exp (t.symm (L (complexify y))))) i =
        m y * ‖h (complexify y)‖ := by
  intro x
  classical
  obtain ⟨k,M,U,s,z,hx,hw⟩ := projective_local E e i (b + exp (t.symm (L (complexify x))))
  obtain ⟨h,ha,he⟩ := lift_complex_section hexp t L b U s (complexify x) hx
  choose F hF hf using fun a => lift_complex_section hexp t L b U (z a) (complexify x) hx
  have hc : Continuous (complexify (d := d)) :=
    continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
  let m := fun y : Fin (d) → ℝ =>
    ((Real.sqrt (1 + ∑ a, ‖F a (complexify y)‖ ^ 2))⁻¹ : ℝ)^M
  have hreal (a : Fin k) : ContDiffAt ℝ 1 (fun y => F a (complexify y)) x :=
    (analytic_real_labels (x := x) (h := F a) (hF a)).contDiffAt
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ a, ‖F a (complexify y)‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y => ‖F a (complexify y)‖ ^ 2)
      (fun a _ => (hreal a).norm_sq ℂ))
  refine ⟨m,h,((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,
    by unfold m; positivity,ha,?_⟩
  filter_upwards [hc.continuousAt.eventually he, hc.continuousAt.eventually (Filter.eventually_all.mpr hf)] with y hy hfy
  obtain ⟨hp, hi⟩ := hy
  have hcoord (a : Fin k) : F a (complexify y) =
      sectionValue U (z a) (ambientBasePoint (b + exp (t.symm (L (complexify y)))).toMul).left hp :=
    (hfy a).choose_spec
  have hval : h (complexify y) =
      sectionValue U s (ambientBasePoint (b + exp (t.symm (L (complexify y)))).toMul).left hp := hi
  change projectiveNorm (projectPoint E e (b + exp (t.symm (L (complexify y))))) i = _
  rw [hw (b + exp (t.symm (L (complexify y)))) hp]
  unfold m
  simp only [hcoord,hval]


end Q484.FourierCut
