import Q484.Curve.HodgeFaithful
import Q484.Curve.HodgeSpanMatch

namespace Q484.Curve
open Module
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

private theorem joint_dim_bound {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (a b : X →ₗ[ℂ] Y) {d : ℕ}
    (ha : finrank ℂ (LinearMap.range a) ≤ d) (hb : finrank ℂ (LinearMap.range b) ≤ d)
    (ht : Function.Injective (a.rangeRestrict.prod b.rangeRestrict)) :
    finrank ℂ X ≤ 2*d := by
  refine (LinearMap.finrank_le_finrank_of_injective ht).trans ?_
  rw [Module.finrank_prod,two_mul]
  exact Nat.add_le_add ha hb

variable {R B M : Type*} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]
  [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]
  [Module B M] [IsScalarTower ℚ B M]

/-- A rational coefficient matching the ground algebra after projection
on each generator gives the required bound after extension of scalars. -/
theorem hodge_component_bound_ring (J : Module.End ℂ (ℂ ⊗[ℚ] M))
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

variable {F E : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup E] [Module ℚ E] {d : ℕ}

open scoped Matrix

theorem hodge_span_bound [FiniteDimensional ℚ M]
    (der : E → Matrix (Fin d) (Fin d) F)
    (inc : R →ₗ[ℚ] E) (ground : B →ₗ[ℚ] E)
    (hspan : ∀ r : R, der (inc r) ∈ Submodule.span F (Set.range fun b : B => der (ground b)))
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin d → ℂ))
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ (r : R) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (r • x)) =
      (der (inc r)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (standard : ∀ (b : B) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (b • x)) =
      (der (ground b)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (faith : ∀ u v : R, (∀ x : M, u • x = v • x) → u = v) :
    finrank ℚ R ≤ 2 * finrank ℚ B := by
  have matching := hodge_matches_span der inc ground hspan H swap period detect natural standard
  let J := H
  let a := hodgeComponent J (hodgeAction R M)
  let b := hodgeComponent (1-J) (hodgeAction R M)
  have split (z : ℂ ⊗[ℚ] R) : a z + b z = hodgeAction R M z := by
    change J.comp _ + (1-J).comp _ = _
    rw [← LinearMap.add_comp, add_sub_cancel, Module.End.one_eq_id, LinearMap.id_comp]
  let t := a.rangeRestrict.prod b.rangeRestrict
  have ht : Function.Injective t := by
    intro x y h
    apply hodgeFaithful R M faith
    rw [← split, ← split]
    exact congrArg₂ (· + ·) (congrArg (fun u => u.1.val) h) (congrArg (fun u => u.2.val) h)
  have ha : finrank ℂ (LinearMap.range a) ≤ finrank ℚ B := by
    apply hodge_component_bound_ring (B := B)
    intro r
    obtain ⟨u,v,hu,hv⟩ := matching r
    exact ⟨u,hu⟩
  have hb : finrank ℂ (LinearMap.range b) ≤ finrank ℚ B := by
    apply hodge_component_bound_ring (B := B)
    intro r
    obtain ⟨u,v,hu,hv⟩ := matching r
    exact ⟨v,hv⟩
  have bound := joint_dim_bound a b ha hb ht
  rw [Module.finrank_baseChange] at bound
  exact bound

end
end Q484.Curve
