import Q484.FourierCut.LiftProjective
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
theorem projective_local_complex
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (x : Fin n → ℂ) :
    ∃ (m : (Fin n → ℂ) → ℝ) (h : (Fin n → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h x ∧
      ∀ᶠ y in 𝓝 x, projectiveNorm (projectPoint E e (exp (t.symm y))) i =
        m y * ‖h y‖ := by
  classical
  obtain ⟨k,M,U,s,z,hx,hw⟩ := projective_local E e i (exp (t.symm x))
  have aux (s' : Γ((ambientBase E.total ℂ).left, U)) :
      ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (exp (t.symm y)).toMul) ∈ U,
        f y = sectionValue U s' (ambientBasePoint (exp (t.symm y)).toMul).left hy := by
    simpa only [ContinuousLinearMap.id_apply,zero_add] using
      lift_complex_section hexp t (ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 U s' x (by simpa using hx)
  obtain ⟨h,ha,he⟩ := aux s
  choose F hF hf using fun a => aux (z a)
  let m := fun y : Fin n → ℂ =>
    ((Real.sqrt (1 + ∑ a, ‖F a y‖ ^ 2))⁻¹ : ℝ)^M
  have hreal (a : Fin k) : ContDiffAt ℝ 1 (F a) x :=
    (show AnalyticAt ℝ (F a) x from (hF a).restrictScalars).contDiffAt
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ a, ‖F a y‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y => ‖F a y‖ ^ 2)
      (fun a _ => (hreal a).norm_sq ℂ))
  refine ⟨m,h,((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,
    by unfold m; positivity,ha,?_⟩
  filter_upwards [he,Filter.eventually_all.mpr hf] with y hy hfy
  obtain ⟨hp, hi⟩ := hy
  have hcoord (a : Fin k) : F a y =
      sectionValue U (z a) (ambientBasePoint (exp (t.symm y)).toMul).left hp :=
    (hfy a).choose_spec
  rw [hw (exp (t.symm y)) hp]
  unfold m
  simp only [hcoord,hi]

end Q484.FourierCut
