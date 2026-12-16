import Mathlib

namespace Q484.Rank

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- The restrictions of automorphisms to each simple coefficient field
take only finitely many values, even for an infinite algebraic extension. -/
theorem finite_orbit_of_definition {ι Z : Type*} [Finite ι]
    (a : ι → K) (f : (K ≃ₐ[ℚ] K) → Z)
    (hfix : ∀ σ τ : K ≃ₐ[ℚ] K, (∀ i, (τ⁻¹ * σ) (a i) = a i) → f σ = f τ) :
    (Set.range f).Finite := by
  classical
  let L := fun i => IntermediateField.adjoin ℚ ({a i} : Set K)
  letI dim (i : ι) : FiniteDimensional ℚ (L i) :=
    IntermediateField.adjoin.finiteDimensional (show IsAlgebraic ℚ (a i) from Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  let r (σ : K ≃ₐ[ℚ] K) (i : ι) : L i →ₐ[ℚ] K :=
    σ.toAlgHom.comp (L i).val
  have h (σ τ : K ≃ₐ[ℚ] K) (he : r σ = r τ) : f σ = f τ := by
    apply hfix
    intro i
    let x : L i := ⟨a i, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton (a i))⟩
    have hx : σ (a i) = τ (a i) := DFunLike.congr_fun (congrFun he i) x
    change τ.symm (σ (a i)) = a i
    rw [hx, AlgEquiv.symm_apply_apply]
  let g : Set.range r → Z := fun y => f y.property.choose
  apply (Set.finite_range g).subset
  rintro _ ⟨σ, rfl⟩
  let y : Set.range r := ⟨r σ, σ, rfl⟩
  exact ⟨y, h _ σ y.property.choose_spec⟩

end Q484.Rank

