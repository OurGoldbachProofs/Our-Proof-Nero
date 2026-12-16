import Mathlib

namespace Q484.Curve

open Module

section
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
  [FiniteDimensional k E]

/-- §12, lines 4230–35. Column space after adjoining a vector. -/
theorem augmented_le_iff (L : Submodule k E) (v : E) :
    finrank k (L ⊔ Submodule.span k {v} : Submodule k E) ≤ finrank k L ↔ v ∈ L := by
  constructor
  · intro h
    have e : L = L ⊔ Submodule.span k {v} :=
      Submodule.eq_of_le_of_finrank_le le_sup_left h
    have hs : Submodule.span k {v} ≤ L := le_trans le_sup_right e.ge
    exact hs (Submodule.subset_span (by simp))
  · intro h
    have hs : Submodule.span k {v} ≤ L := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact h
    rw [sup_eq_left.mpr hs]

/-- The maximal rank test at every specialization reduces to the full-rank
specializations. The lower-rank fibres cost at most one extra column. -/
theorem maximal_columns_test {ι : Type*} (L : ι → Submodule k E)
    (v : E) (r : ℕ) (bound : ∀ i, finrank k (L i) ≤ r) :
    (∀ i, finrank k (L i ⊔ Submodule.span k {v} : Submodule k E) ≤ r) ↔
    ∀ i, finrank k (L i) = r → v ∈ L i := by
  constructor
  · intro h i hi
    exact (augmented_le_iff _ _).mp ((h i).trans hi.ge)
  · intro h i
    rcases (bound i).eq_or_lt with he | hl
    · exact ((augmented_le_iff _ _).mpr (h i he)).trans he.le
    · have hs := Submodule.finrank_sup_add_finrank_inf_eq (L i) (Submodule.span k {v})
      have hv : finrank k (Submodule.span k {v}) ≤ 1 := by
        let w : Submodule.span k {v} := ⟨v, Submodule.subset_span (by simp)⟩
        let f := LinearMap.toSpanSingleton k (Submodule.span k {v}) w
        have hf : Function.Surjective f := by
          intro x
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
          exact ⟨a, Subtype.ext ha⟩
        simpa using LinearMap.finrank_le_finrank_of_surjective hf
      omega

/-- Lines 4240ff. A lift and its translates by the vertical tangent
space remain in the admissible family. -/
theorem vertical_le_fixed {ι : Type*} (L : ι → Submodule k E)
    (K : Submodule k E) (admissible : ι → Set E)
    (lift : ∀ i, (admissible i).Nonempty)
    (translate : ∀ i y, y ∈ admissible i → ∀ z ∈ K, y + z ∈ admissible i)
    (bound : ∀ i y, y ∈ admissible i →
      finrank k (L i ⊔ Submodule.span k {y} : Submodule k E) ≤ finrank k (L i)) :
    K ≤ ⨅ i, L i := by
  refine le_iInf fun i z hz => ?_
  obtain ⟨y, hy⟩ := lift i
  have h := (L i).sub_mem ((augmented_le_iff _ _).mp
    (bound i _ (translate i y hy z hz))) ((augmented_le_iff _ _).mp (bound i y hy))
  simpa using h
end

/-- After rationalization, multiples obtained by evaluation suffice.
The ambient point space may have infinite dimension. -/
theorem evaluation_rank_bound {D W : Type*} [AddCommGroup D] [Module ℚ D]
    [FiniteDimensional ℚ D] [AddCommGroup W] [Module ℚ W]
    (ev : D →ₗ[ℚ] W) (S : Set W)
    (factor : ∀ y ∈ S, ∃ c : ℚ, c ≠ 0 ∧ ∃ f, ev f = c • y) :
    FiniteDimensional ℚ (Submodule.span ℚ S) ∧
    finrank ℚ (Submodule.span ℚ S) ≤ finrank ℚ D := by
  have h : Submodule.span ℚ S ≤ LinearMap.range ev := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    obtain ⟨c, hc, f, hf⟩ := factor y hy
    exact ⟨c⁻¹ • f, by rw [map_smul, hf, inv_smul_smul₀ hc]⟩
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h)
    (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le ev)⟩

end Q484.Curve
