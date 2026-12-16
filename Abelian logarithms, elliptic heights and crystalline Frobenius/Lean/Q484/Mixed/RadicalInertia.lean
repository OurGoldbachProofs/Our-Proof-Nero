import Mathlib

namespace Q484.Mixed

theorem radical_fixed_iff {K Ω T : Type} [Field K] [Field Ω] [Algebra K Ω]
    (D : IntermediateField K Ω) (y : T → Ωˣ) (σ : Ω ≃ₐ[K] Ω) :
    (∀ x ∈ D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω))), σ x = x) ↔
      (∀ x ∈ D, σ x = x) ∧ (∀ i, σ (y i : Ω) = (y i : Ω)) := by
  let fixed : IntermediateField K Ω :=
    { carrier := {x | σ x = x}
      zero_mem' := map_zero σ
      one_mem' := map_one σ
      add_mem' := fun {x z} hx hz =>
        (map_add σ x z).trans (congrArg₂ (· + ·) hx hz)
      mul_mem' := fun {x z} hx hz =>
        (map_mul σ x z).trans (congrArg₂ (· * ·) hx hz)
      inv_mem' := fun {x} hx => (map_inv₀ σ x).trans (congrArg Inv.inv hx)
      algebraMap_mem' := fun k => σ.commutes k }
  have iff_le (E : IntermediateField K Ω) : (∀ x ∈ E, σ x = x) ↔ E ≤ fixed :=
    ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩
  rw [iff_le, sup_le_iff, IntermediateField.adjoin_le_iff, iff_le D]
  refine and_congr_right fun _ => ⟨fun h i => h ⟨i, rfl⟩, ?_⟩
  rintro h _ ⟨i, rfl⟩
  exact h i

end Q484.Mixed
