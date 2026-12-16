import Q484.Curve.SigmaContainsBase

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct Matrix CategoryTheory.MonObj
attribute [local instance] endRatAlgebra
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

theorem sigmaPeriodIntegral {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    {d : ℕ} (A : AbelianVariety F) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))))
    {M : Type*} [AddCommGroup M] [Module ℚ M] [Module (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))).map (algebraMap F ℂ) *ᵥ period x) :
    ∀ (u : ℚ ⊗[ℤ] fieldEndRing A F) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x := by
  intro u x
  let p : (ℚ ⊗[ℤ] fieldEndRing A F) →+ (Fin d → ℂ) := {
    toFun z := period (z • x)
    map_zero' := (congrArg period (zero_smul (ℚ ⊗[ℤ] fieldEndRing A F) x)).trans (map_zero period)
    map_add' := by intros; rw [add_smul,map_add] }
  let q : (ℚ ⊗[ℤ] fieldEndRing A F) →+ (Fin d → ℂ) := {
    toFun z := (algebraMap F ℂ).mapMatrix (LinearMap.toMatrix' (ρ z)) *ᵥ period x
    map_zero' := by rw [map_zero,map_zero,map_zero,Matrix.zero_mulVec]
    map_add' := by intros; rw [map_add,map_add,map_add,Matrix.add_mulVec] }
  refine rationalLogExt (AddMonoidHom.id (ℚ ⊗[ℤ] fieldEndRing A F))
    (fun z => ⟨z,rfl⟩) p q ?_ u
  intro z
  obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F z
  change period (rationalTensor _ (fieldEnd A F f) • x) =
    (LinearMap.toMatrix' (ρ (rationalTensor _ (fieldEnd A F f)))).map (algebraMap F ℂ) *ᵥ period x
  rw [deriv,LinearMap.toMatrix'_toLin',natural]

theorem sigmaPeriodKernel {F E M : Type*} [Field F] [Algebra F ℂ] [Ring E]
    [AddCommGroup M] [Module ℚ M] [Module E M] {d : ℕ}
    (ρ : E →+* Module.End F (Fin d → F)) (period : M →ₗ[ℚ] (Fin d → ℂ))
    (span : Submodule.span ℂ (Set.range period) = ⊤)
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x)
    (u v : E) (h : ∀ x : M, u • x = v • x) : ρ u = ρ v := by
  let f := fun z => Matrix.toLin' ((LinearMap.toMatrix' (ρ z)).map (algebraMap F ℂ))
  have sub : Submodule.span ℂ (Set.range period) ≤ LinearMap.ker (f u - f v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change f u (period x) - f v (period x) = 0
    apply sub_eq_zero.mpr
    exact (nat u x).symm.trans ((congrArg period (h x)).trans (nat v x))
  rw [span] at sub
  have eq : f u = f v := sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique sub))
  have he := Matrix.toLin'.injective eq
  apply LinearMap.toMatrix'.injective
  ext i j
  apply (algebraMap F ℂ).injective
  exact congrArg (fun B => B i j) he

end Q484.Curve
