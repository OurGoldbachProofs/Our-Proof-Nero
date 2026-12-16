import Q484.Curve.HodgeAction

namespace Q484.Curve
open Module
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 500000

variable {R M : Type*} [DivisionRing R] [Algebra ℚ R]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]

private theorem hodge_joint_surjective {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (a b : X →ₗ[ℂ] Y) {d : ℕ} (hd : finrank ℂ X = 2*d)
    (ha : finrank ℂ (LinearMap.range a) ≤ d) (hb : finrank ℂ (LinearMap.range b) ≤ d)
    (ht : Function.Injective (a.rangeRestrict.prod b.rangeRestrict)) :
    Function.Surjective (a.rangeRestrict.prod b.rangeRestrict) := by
  have he : finrank ℂ X = finrank ℂ (LinearMap.range a × LinearMap.range b) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective ht)
    rw [hd, Module.finrank_prod, two_mul]
    exact Nat.add_le_add ha hb
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := a.rangeRestrict.prod b.rangeRestrict) he).mp ht

theorem hodgeProjector_mem [FiniteDimensional ℚ R] [Nontrivial M]
    (J : Module.End ℂ (ℂ ⊗[ℚ] M)) {d : ℕ} (hd : finrank ℚ R = 2*d)
    (h₁ : finrank ℂ (LinearMap.range (hodgeComponent J (hodgeAction R M))) ≤ d)
    (h₂ : finrank ℂ (LinearMap.range (hodgeComponent (1-J) (hodgeAction R M))) ≤ d) :
    J ∈ LinearMap.range (hodgeAction R M) := by
  let a := hodgeComponent J (hodgeAction R M)
  let b := hodgeComponent (1-J) (hodgeAction R M)
  have split (z : ℂ ⊗[ℚ] R) : a z + b z = hodgeAction R M z := by
    change J.comp _ + (1-J).comp _ = _
    rw [← LinearMap.add_comp, add_sub_cancel, Module.End.one_eq_id, LinearMap.id_comp]
  let t := a.rangeRestrict.prod b.rangeRestrict
  have ht : Function.Injective t := by
    intro x y h
    apply hodgeAction_injective R M
    rw [← split, ← split]
    exact congrArg₂ (· + ·) (congrArg (fun u => u.1.val) h) (congrArg (fun u => u.2.val) h)
  have hs := hodge_joint_surjective a b (d := d) (by rw [Module.finrank_baseChange, hd]) h₁ h₂ ht
  have hunit : hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] (1 : R)) = 1 := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c m => rw [hodgeAction_tmul, one_smul, one_smul]; rfl
  have ha : J ∈ LinearMap.range a := by
    refine ⟨(1 : ℂ) ⊗ₜ[ℚ] (1 : R), ?_⟩
    change J.comp (hodgeAction R M _) = J
    rw [hunit, Module.End.one_eq_id, LinearMap.comp_id]
  obtain ⟨z,hz⟩ := hs (⟨J,ha⟩,0)
  have hza : a z = J := congrArg (fun u => u.1.val) hz
  have hzb : b z = 0 := congrArg (fun u => u.2.val) hz
  exact ⟨z, by rw [← split, hza, hzb, add_zero]⟩

theorem hodge_geometric_action [FiniteDimensional ℚ R] [Nontrivial M]
    {D : Type*} [DivisionRing D] [Module D M]
    (J : Module.End ℂ (ℂ ⊗[ℚ] M)) {d : ℕ} (hd : finrank ℚ R = 2*d)
    (h₁ : finrank ℂ (LinearMap.range (hodgeComponent J (hodgeAction R M))) ≤ d)
    (h₂ : finrank ℂ (LinearMap.range (hodgeComponent (1-J) (hodgeAction R M))) ≤ d)
    (realize : ∀ P : M →ₗ[ℚ] M, Commute (P.baseChange ℂ) J → ∃ u : D, ∀ x, P x = u • x)
    (P : M →ₗ[R] M) : ∃ u : D, ∀ x, P x = u • x := by
  obtain ⟨z,hz⟩ := hodgeProjector_mem J hd h₁ h₂
  apply realize (P.restrictScalars ℚ)
  rw [← hz]
  exact hodgeAction_commutes R M P z

end
end Q484.Curve
