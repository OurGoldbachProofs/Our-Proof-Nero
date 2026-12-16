import Q484.Tubes.ProjectiveLocal
import Q484.Tubes.Lipschitz

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal

namespace Q484.Tubes
open Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx]

theorem log_lipschitz
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : A.variety.left ⟶ space Idx K) (i : Idx)
    {S : Set (Fin n → ℂ)} (hS : IsCompact S) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun z ↦ projectiveNorm (projectPoint E e (exp (t.symm z))) i) S := by
  apply lipschitzOn_factor_norm hS
  intro x _
  obtain ⟨k,M,V,s,z,hx,he⟩ := projective_local E e i (exp (t.symm x))
  have loc (a : Γ((ambientBase E.total ℂ).left,V)) :
      ∃ f : (Fin n → ℂ) → ℂ, ContDiffAt ℝ 1 f x ∧
        ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (exp (t.symm y)).toMul) ∈ V,
          f y = sectionValue V a (ambientBasePoint (exp (t.symm y)).toMul).left hy := by
    obtain ⟨f,hf,hg⟩ := translated_section hexp t V a _ hx
    have hr : AnalyticAt ℝ f 0 := hf.restrictScalars
    have hd : ContDiffAt ℝ 1 (fun y ↦ y - x) x :=
      contDiffAt_id.sub (show ContDiffAt ℝ 1 (fun _ : Fin n → ℂ ↦ x) x from contDiffAt_const)
    have ht : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
      simpa using hd.continuousAt.tendsto
    refine ⟨fun y ↦ f (y - x), ContDiffAt.comp x (g := f) (f := fun y ↦ y - x) ?_ hd, ?_⟩
    · simpa using (show ContDiffAt ℝ 1 f 0 from hr.contDiffAt)
    filter_upwards [ht.eventually hg] with y hy
    have eq : exp (t.symm x) + exp (t.symm (y - x)) = exp (t.symm y) := by
      rw [← map_add, ← map_add, add_comm, sub_add_cancel]
    rw [eq] at hy
    exact hy
  obtain ⟨h,hh,eh⟩ := loc s
  choose F hF eF using fun a ↦ loc (z a)
  have hs : ContDiffAt ℝ 1 (fun y ↦ 1 + ∑ a, ‖F a y‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y ↦ ‖F a y‖ ^ 2)
      (fun a _ ↦ (hF a).norm_sq ℂ))
  refine ⟨fun y ↦ ((Real.sqrt (1 + ∑ a, ‖F a y‖ ^ 2))⁻¹ : ℝ)^M,h,
    ((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,hh,?_⟩
  filter_upwards [eh, eventually_all.mpr eF] with y hy ey
  obtain ⟨hm,hv⟩ := hy
  have ef (a : Fin k) : F a y =
      sectionValue V (z a) (ambientBasePoint (exp (t.symm y)).toMul).left hm := (ey a).choose_spec
  rw [he _ hm, hv]
  simp only [ef]

end Q484.Tubes

