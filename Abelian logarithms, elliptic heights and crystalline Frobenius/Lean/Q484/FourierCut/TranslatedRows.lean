import Q484.FourierCut.ProjectiveRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

theorem shifted_complex_label
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (b : fieldRows E.total ℂ) (U : (ambientBase E.total ℂ).left.Opens) (s : Γ((ambientBase E.total ℂ).left, U))
    (x : Fin d → ℂ)
    (hx : pointSupport _ (ambientBasePoint (b + complexLabel exp basis comparison x).toMul) ∈ U) :
    ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (b + complexLabel exp basis comparison y).toMul) ∈ U,
        f y =
          sectionValue U s (ambientBasePoint (b + complexLabel exp basis comparison y).toMul).left hy := by
  obtain ⟨f,ha,hf⟩ := translated_section hexp t U s _ hx
  let L : (Fin d → ℂ) →ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) :=
    { toFun := fun z ↦ ∑ j, z j • comparison (1 ⊗ₜ[ℤ] basis j)
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
        smul_smul, smul_eq_mul] }
  let B := (t.toLinearMap.comp L).toContinuousLinearMap
  let g := fun z : Fin d → ℂ ↦ B (z - x)
  have hdiff : AnalyticAt ℂ (fun z : Fin d → ℂ ↦ z - x) x :=
    (show AnalyticAt ℂ id x from analyticAt_id).sub
      (show AnalyticAt ℂ (fun _ : Fin d → ℂ ↦ x) x from analyticAt_const)
  have hg : AnalyticAt ℂ g x :=
    (B.analyticAt (x - x)).comp (f := fun z ↦ z - x) hdiff
  have hzero : g x = 0 := by simp [g]
  have ht : Tendsto g (𝓝 x) (𝓝 0) := by
    rw [← hzero]
    exact hg.continuousAt.tendsto
  refine ⟨f ∘ g, (show AnalyticAt ℂ f (g x) by rw [hzero]; exact ha).comp hg, ?_⟩
  filter_upwards [ht.eventually hf] with y hy
  have eq : complexLabel exp basis comparison x + exp (t.symm (g y)) =
      complexLabel exp basis comparison y := by
    change exp (L x) + exp (t.symm (t (L (y - x)))) = exp (L y)
    rw [LinearEquiv.symm_apply_apply, map_sub, ← map_add, add_comm, sub_add_cancel]
  rw [add_assoc, eq] at hy
  exact hy


variable {Idx : Type} [Fintype Idx]
theorem shifted_projective_real
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥) (b : fieldRows E.total ℂ) :
    ∃ x, projectiveNorm (projectPoint E e (b + label exp basis comparison x)) i ≠ 0 := by
  let P := fun y : Fin d → ℂ =>
    inChart (projectPoint E e (b + complexLabel exp basis comparison y)) i
  have hne : ∃ y, P y := by
    obtain ⟨p,hp⟩ := projective_witness E e i hi
    obtain ⟨y,hy⟩ := complexLabel_surjective exp basis comparison hs (p - b)
    exact ⟨y,by unfold P; rw [hy, add_comm b, sub_add_cancel]; exact hp⟩
  have hloc : ∀ x, ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ↔ P y := by
    intro x
    obtain ⟨j,hj⟩ := project_chart (projectPoint E e (b + complexLabel exp basis comparison x))
    obtain ⟨V,z,hm,hz⟩ := projective_pull E e j
    obtain ⟨f,hf,he⟩ := shifted_complex_label hexp t basis comparison b V (z i) x ((hm _).mpr hj)
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with y hy
    obtain ⟨hp,hval⟩ := hy
    have h := (hm _).mp hp
    rw [hval, hz _ hp h i]
    exact affineCoord_ne _ j h i
  obtain ⟨x,hx⟩ := real_witness P hloc hne
  exact ⟨x, (projectiveNorm_ne _ i).mpr hx⟩


theorem translated_siteTube_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {Idx : Type} [Fintype Idx]
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥) (b : fieldRows E.total ℂ)
    : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (margin : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * margin ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * margin →
      (siteTube N margin {x | projectiveNorm (projectPoint E e (b + label exp basis comparison x)) i < margin}).card *
        W ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) := by
  apply rows_siteTube_count (fun x => projectiveNorm (projectPoint E e (b + label exp basis comparison x)) i)
  apply analytic_polar_count exp basis comparison inc
    (fun p => projectiveNorm (projectPoint E e (b + p)) i)
    (shifted_projective_real hexp hs t basis comparison e i hi b) _ 0 41 (by norm_num)
  intro x
  classical
  obtain ⟨k,M,U,s,z,hx,hw⟩ := projective_local E e i (b + label exp basis comparison x)
  obtain ⟨h,ha,he⟩ := shifted_complex_label hexp t basis comparison b U s (complexify x) hx
  choose F hF hf using fun a => shifted_complex_label hexp t basis comparison b U (z a) (complexify x) hx
  have hc : Continuous (complexify (d := g+1)) :=
    continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
  let m := fun y : Fin (g+1) → ℝ =>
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
      sectionValue U (z a) (ambientBasePoint (b + label exp basis comparison y).toMul).left hp :=
    (hfy a).choose_spec
  have hval : h (complexify y) =
      sectionValue U s (ambientBasePoint (b + label exp basis comparison y).toMul).left hp := hi
  change projectiveNorm (projectPoint E e (b + label exp basis comparison y)) i = _
  rw [hw (b + label exp basis comparison y) hp]
  unfold m
  simp only [hcoord,hval]


end Q484.FourierCut
