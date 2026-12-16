import Q484.Readout.TranslatedChart
import Q484.Tubes.Labels

open AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 2400000 in
theorem chart_label
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {ρ : Type} [Fintype ρ] (C : RegularChart E.total E.origin ρ)
    (x : Fin d → ℝ)
    (hx : (label exp basis comparison x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (i : ρ) :
    ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f (fun j ↦ (x j : ℂ)) ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : (label exp basis comparison y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        f (fun j ↦ (y j : ℂ)) = C.eval (label exp basis comparison y).toMul hy i := by
  obtain ⟨f,ha,hf⟩ := translatedChart hexp t C _ hx i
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


