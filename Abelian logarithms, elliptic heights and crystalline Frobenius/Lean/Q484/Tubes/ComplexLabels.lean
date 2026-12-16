import Q484.Tubes.AmbientLabel

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

section
variable {d : ℕ} {V G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (exp : V →+ G) (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)

noncomputable def complexLabel (x : Fin d → ℂ) : G :=
  exp (∑ i, x i • comparison (1 ⊗ₜ[ℤ] basis i))

theorem complexLabel_ofReal (x : Fin d → ℝ) :
    complexLabel exp basis comparison (fun i ↦ (x i : ℂ)) =
      label exp basis comparison x := rfl

theorem complexLabel_surjective (hs : Function.Surjective exp) :
    Function.Surjective (complexLabel exp basis comparison) := by
  let B := (basis.baseChange ℂ).map comparison
  intro y
  obtain ⟨v, rfl⟩ := hs y
  refine ⟨fun i ↦ B.repr v i, ?_⟩
  unfold complexLabel
  apply congrArg exp
  have he (i : Fin d) : B i = comparison (1 ⊗ₜ[ℤ] basis i) := by
    simp only [B, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  simp_rw [← he]
  exact B.sum_repr v

end

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 2400000

theorem complex_label
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U : (ambientBase E.total ℂ).left.Opens) (s : Γ((ambientBase E.total ℂ).left, U))
    (x : Fin d → ℂ)
    (hx : pointSupport _ (ambientBasePoint (complexLabel exp basis comparison x).toMul) ∈ U) :
    ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : pointSupport _ (ambientBasePoint (complexLabel exp basis comparison y).toMul) ∈ U,
        f y =
          sectionValue U s (ambientBasePoint (complexLabel exp basis comparison y).toMul).left hy := by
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
  rw [eq] at hy
  exact hy

end Q484.Tubes

