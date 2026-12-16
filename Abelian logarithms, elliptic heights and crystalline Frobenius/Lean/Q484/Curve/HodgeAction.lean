import Q484.Curve.SigmaGenericConclusion

namespace Q484.Curve
open Module
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

section
variable (R M : Type*) [Ring R] [Algebra ℚ R]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]

def hodgeAction : (ℂ ⊗[ℚ] R) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℚ] M) :=
  (LinearMap.tensorProduct ℚ ℂ M M).comp
    ((Algebra.lsmul ℚ ℚ M : R →ₐ[ℚ] Module.End ℚ M).toLinearMap.baseChange ℂ)

theorem hodgeAction_tmul (a b : ℂ) (r : R) (m : M) :
    hodgeAction R M (a ⊗ₜ[ℚ] r) (b ⊗ₜ[ℚ] m) = a • (b ⊗ₜ[ℚ] (r • m)) := by
  rw [hodgeAction, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  rfl

end
section
variable (R M : Type*) [DivisionRing R] [Algebra ℚ R]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]

theorem hodgeAction_injective [Nontrivial M] : Function.Injective (hodgeAction R M) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  let f := (LinearMap.toSpanSingleton R M x).restrictScalars ℚ
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    exact (smul_eq_zero.mp (show r • x = 0 from hr)).resolve_right hx
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  have hl : Function.LeftInverse (g.baseChange ℂ) (f.baseChange ℂ) := by
    intro y
    change ((g.baseChange ℂ).comp (f.baseChange ℂ)) y = y
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
    rfl
  have he (z : ℂ ⊗[ℚ] R) :
      hodgeAction R M z ((1 : ℂ) ⊗ₜ[ℚ] x) = f.baseChange ℂ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a r =>
      rw [hodgeAction_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
  intro u v h
  apply hl.injective
  rw [← he, ← he, h]

theorem hodgeAction_commutes (P : M →ₗ[R] M) (z : ℂ ⊗[ℚ] R) :
    Commute ((P.restrictScalars ℚ).baseChange ℂ) (hodgeAction R M z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | tmul a r =>
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      simp only [Module.End.mul_apply, hodgeAction_tmul, map_smul, LinearMap.baseChange_tmul,
        LinearMap.restrictScalars_apply]

end
variable {R M : Type*} [Ring R] [Algebra ℚ R]
  [AddCommGroup M] [Module ℚ M]

def hodgeComponent (J : Module.End ℂ (ℂ ⊗[ℚ] M))
    (ρ : (ℂ ⊗[ℚ] R) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℚ] M)) :
    (ℂ ⊗[ℚ] R) →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℚ] M) where
  toFun z := J.comp (ρ z)
  map_add' := by intros; simp [LinearMap.comp_add]
  map_smul' := by intros; apply LinearMap.ext; intro v; simp

end
end Q484.Curve

