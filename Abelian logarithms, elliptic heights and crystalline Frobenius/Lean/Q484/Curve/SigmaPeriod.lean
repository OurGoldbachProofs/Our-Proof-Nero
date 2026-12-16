import Q484.Curve.HodgeBlocks

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix ComplexConjugate
set_option maxHeartbeats 1400000

theorem sigmaPeriod {F E M : Type*} [Field F] [Algebra F ℂ] [Ring E]
    [AddCommGroup M] [Module ℚ M] [Module E M] {g : ℕ}
    (period : M →ₗ[ℚ] (Fin g → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (ρ : E →+* Module.End F (Fin g → F))
    (nat : ∀ (u : E) x, period (u • x) =
      (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ period x) :
    Submodule.span ℂ (Set.range period) = ⊤ ∧
    ∃ (H : Module.End ℂ (ℂ ⊗[ℚ] M)) (π : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin g → ℂ)),
      (∀ x : M, π ((1 : ℂ) ⊗ₜ[ℚ] x) = period x) ∧
      (∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x)) ∧
      Function.Surjective π ∧
      (∀ x y, π x = π y ↔ H x = H y) ∧
      ∀ (u : E) (x : M), π ((1 : ℂ) ⊗ₜ[ℚ] (u • x)) =
        (LinearMap.toMatrix' (ρ u)).map (algebraMap F ℂ) *ᵥ π ((1 : ℂ) ⊗ₜ[ℚ] x) := by
  let π := (LinearMap.fst ℂ (Fin g → ℂ) (Fin g → ℂ)).comp e.toLinearMap
  let H := e.symm.toLinearMap.comp (π.prod (0 : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin g → ℂ)))
  have hπ (x : M) : π ((1 : ℂ) ⊗ₜ[ℚ] x) = period x := congrArg Prod.fst (he x)
  have hH (x : ℂ ⊗[ℚ] M) : e (H x) = ((e x).1,0) := e.apply_symm_apply _
  have onto : Function.Surjective π := fun y =>
    ⟨e.symm (y,0),congrArg Prod.fst (e.apply_symm_apply (y,0))⟩
  have tm (z : ℂ) (x : M) : e (z ⊗ₜ[ℚ] x) = z • (period x,fun i => conj (period x i)) := by
    rw [← he,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  have hc (x : ℂ ⊗[ℚ] M) : e (hodgeConjugation M x) =
      (fun i => conj ((e x).2 i),fun i => conj ((e x).1 i)) := by
    induction x using TensorProduct.induction_on with
    | zero => ext <;> simp
    | add x y hx hy =>
      rw [map_add,map_add,hx,hy,map_add]
      ext <;> simp
    | tmul z x =>
      rw [hodgeConjugation_tmul,tm,tm]
      ext <;> simp
  refine ⟨?_,H,π,hπ,?_,onto,?_,?_⟩
  · apply top_unique
    intro y hy
    clear hy
    obtain ⟨x,rfl⟩ := onto y
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul z x =>
      change (e (z ⊗ₜ[ℚ] x)).1 ∈ _
      rw [tm]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨x,rfl⟩)
  · intro x
    apply e.injective
    rw [hc,hH,LinearMap.sub_apply,Module.End.one_apply,map_sub,hH,hc]
    ext <;> simp
  · intro x y
    constructor
    · intro h
      apply e.injective
      rw [hH,hH]
      exact congrArg (fun z => (z,(0 : Fin g → ℂ))) h
    · intro h
      have hh := congrArg e h
      rw [hH,hH] at hh
      have hh₁ := congrArg Prod.fst hh
      exact hh₁
  · intro u x
    rw [hπ,hπ,nat]

end Q484.Curve
