import Q484.Curve.HodgeProjector

namespace Q484.Curve
open Module
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {R B M : Type*} [DivisionRing R] [Algebra ℚ R] [FiniteDimensional ℚ R]
  [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]
  [Module B M] [IsScalarTower ℚ B M]

/-- A rational coefficient matching the ground algebra after projection
on each generator gives the required bound after extension of scalars. -/
theorem hodge_component_bound (J : Module.End ℂ (ℂ ⊗[ℚ] M))
    (matchesBlock : ∀ r : R, ∃ b : ℂ ⊗[ℚ] B,
      J.comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = J.comp (hodgeAction B M b)) :
    finrank ℂ (LinearMap.range (hodgeComponent J (hodgeAction R M))) ≤ finrank ℚ B := by
  let f := hodgeComponent J (hodgeAction R M)
  let g := hodgeComponent J (hodgeAction B M)
  have h : LinearMap.range f ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a r =>
      obtain ⟨b,hb⟩ := matchesBlock r
      have he : f ((1 : ℂ) ⊗ₜ[ℚ] r) = g b := hb
      refine ⟨a • b, ?_⟩
      rw [map_smul, ← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (Submodule.finrank_mono h).trans
    ((LinearMap.finrank_range_le g).trans_eq Module.finrank_baseChange)

/-- Hodge realization is only needed for rational operators preserving the two summands. -/
theorem hodge_saturation_input {D : Type*} [DivisionRing D] [Module D M]
    {I : Type*} (a : I → ℕ) {d g n : ℕ} (size : finrank ℚ B = d)
    (hg : 0 < g) (hsize : finrank ℚ M = 2*g)
    (J : Module.End ℂ (ℂ ⊗[ℚ] M))
    (matchesBlock : (∀ i, a i * d = g*n) → ∀ r : R,
      ∃ b c : ℂ ⊗[ℚ] B,
        J.comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = J.comp (hodgeAction B M b) ∧
        (1-J).comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = (1-J).comp (hodgeAction B M c))
    (realize : ∀ P : M →ₗ[ℚ] M, Commute (P.baseChange ℂ) J → ∃ u : D, ∀ x, P x = u • x) :
    (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ u : D, ∀ z, P z = u • z := by
  intro hbal hdouble
  haveI : Nontrivial M := by
    by_contra h
    haveI : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
    have hz : finrank ℚ M = 0 := Module.finrank_zero_of_subsingleton
    omega
  refine hodge_geometric_action J hdouble ?_ ?_ realize
  · rw [← size]
    apply hodge_component_bound (B := B)
    intro r
    obtain ⟨b,c,hb,hc⟩ := matchesBlock hbal r
    exact ⟨b,hb⟩
  · rw [← size]
    apply hodge_component_bound (B := B)
    intro r
    obtain ⟨b,c,hb,hc⟩ := matchesBlock hbal r
    exact ⟨c,hc⟩

end
end Q484.Curve
