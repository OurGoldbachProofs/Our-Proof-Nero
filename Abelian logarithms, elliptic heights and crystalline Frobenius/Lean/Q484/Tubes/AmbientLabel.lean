import Q484.Arch.ComplexExponential
import Q484.Geometry.Translations
import Q484.Geometry.PullChart
import Q484.Local.AmbientValue
import Q484.Tubes.Labels

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 2400000

private theorem translatedPoint (x y : fieldRows E.total ℂ) :
    ambientBasePoint y.toMul ≫ pointTranslation (ambientAddEquiv E.total ℂ x) =
      ambientBasePoint (x + y).toMul := by
  exact (pointTranslation_apply (ambientAddEquiv E.total ℂ x)
    (ambientAddEquiv E.total ℂ y)).trans
    (congrArg Additive.toMul (map_add (ambientAddEquiv E.total ℂ) x y).symm)

theorem translated_section
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp) {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (U : (ambientBase E.total ℂ).left.Opens) (s : Γ((ambientBase E.total ℂ).left, U))
    (x : fieldRows E.total ℂ) (hx : pointSupport _ (ambientBasePoint x.toMul) ∈ U) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
        ∃ hz : pointSupport _ (ambientBasePoint (x + exp (t.symm z)).toMul) ∈ U,
          f z = sectionValue U s (ambientBasePoint (x + exp (t.symm z)).toMul).left hz := by
  let T := pointTranslation (ambientAddEquiv E.total ℂ x)
  have h0 : baseOrigin ℂ E.origin ≫ T = ambientBasePoint x.toMul := by
    have he := translatedPoint (E := E) x 0
    rw [add_zero] at he
    have hz : baseOrigin ℂ E.origin = ambientBasePoint (0 : fieldRows E.total ℂ).toMul := by
      rw [Q484.Local.baseOrigin_one]
      exact (congrArg Additive.toMul (map_zero (ambientAddEquiv E.total ℂ))).symm
    rw [hz]
    exact he
  have hm : pointSupport _ (baseOrigin ℂ E.origin) ∈ T.left ⁻¹ᵁ U := by
    change pointSupport _ (baseOrigin ℂ E.origin ≫ T) ∈ U
    rwa [h0]
  obtain ⟨f,hf,he,_⟩ := h t _ hm (T.left.app U s)
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with z hz
  obtain ⟨hmz,hv⟩ := hz
  have hh : ∃ hmem : pointSupport _ (ambientBasePoint (exp (t.symm z)).toMul ≫ T) ∈ U,
      f z = sectionValue U s (ambientBasePoint (exp (t.symm z)).toMul ≫ T).left hmem :=
    ⟨hmz,hv⟩
  unfold T at hh
  rw [translatedPoint (E := E)] at hh
  exact hh

theorem ambient_label
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U : (ambientBase E.total ℂ).left.Opens) (s : Γ((ambientBase E.total ℂ).left, U))
    (x : Fin d → ℝ)
    (hx : pointSupport _ (ambientBasePoint (label exp basis comparison x).toMul) ∈ U) :
    ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f (fun j ↦ (x j : ℂ)) ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (label exp basis comparison y).toMul) ∈ U,
        f (fun j ↦ (y j : ℂ)) =
          sectionValue U s (ambientBasePoint (label exp basis comparison y).toMul).left hy := by
  obtain ⟨f,ha,hf⟩ := translated_section hexp t U s _ hx
  let u : (Fin d → ℝ) → (Fin d → ℂ) := fun y j ↦ (y j : ℂ)
  let L : (Fin d → ℂ) →ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) :=
    { toFun := fun z ↦ ∑ j, z j • comparison (1 ⊗ₜ[ℤ] basis j)
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
        smul_smul, smul_eq_mul] }
  let B := (t.toLinearMap.comp L).toContinuousLinearMap
  let g := fun z : Fin d → ℂ ↦ B (z - u x)
  have hdiff : AnalyticAt ℂ (fun z : Fin d → ℂ ↦ z - u x) (u x) :=
    (show AnalyticAt ℂ id (u x) from analyticAt_id).sub
      (show AnalyticAt ℂ (fun _ : Fin d → ℂ ↦ u x) (u x) from analyticAt_const)
  have hg : AnalyticAt ℂ g (u x) :=
    (B.analyticAt (u x - u x)).comp (f := fun z ↦ z - u x) hdiff
  have hzero : g (u x) = 0 := by simp [g]
  have hu : Continuous u := continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
  have ht : Tendsto (g ∘ u) (𝓝 x) (𝓝 0) := by
    rw [← hzero]
    exact hg.continuousAt.tendsto.comp hu.continuousAt.tendsto
  refine ⟨f ∘ g, (show AnalyticAt ℂ f (g (u x)) by rw [hzero]; exact ha).comp hg, ?_⟩
  filter_upwards [ht.eventually hf] with y hy
  have eq : label exp basis comparison x + exp (t.symm ((g ∘ u) y)) =
      label exp basis comparison y := by
    change exp (L (u x)) + exp (t.symm (t (L (u y - u x)))) = exp (L (u y))
    rw [LinearEquiv.symm_apply_apply, map_sub, ← map_add, add_comm, sub_add_cancel]
  rw [eq] at hy
  exact hy

end Q484.Tubes
