import Mathlib

namespace Q484.Mixed

open IntermediateField

/-- Once the base layer contains all roots of unity of the given level,
the chosen radicals of ground-field units generate a normal extension. -/
theorem radical_normal {K Ω T : Type} [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] [IsAlgClosed Ω] {N : ℕ}
    (D : IntermediateField K Ω) [Normal K D]
    (hμ : ∀ z : Ω, z ^ N = 1 → z ∈ D)
    (a : T → Kˣ) (y : T → Ωˣ)
    (hy : ∀ i, (y i : Ω) ^ N = algebraMap K Ω (a i : K)) :
    Normal K ↥(D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))) := by
  let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
  have hD : D ≤ F := le_sup_left
  have hF : ∀ i, (y i : Ω) ∈ F := by
    intro i
    exact (show IntermediateField.adjoin K (Set.range (fun j => (y j : Ω))) ≤ F
      from le_sup_right) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  apply normal_iff_forall_map_le.mpr
  intro σ
  rw [IntermediateField.map_sup, IntermediateField.adjoin_map]
  refine sup_le ((normal_iff_forall_map_le.mp (inferInstance : Normal K D) σ).trans hD)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hpow : σ (y i : Ω) ^ N = (y i : Ω) ^ N := by
    rw [← map_pow, hy i, σ.commutes]
  have hratio := hμ (σ (y i : Ω) / (y i : Ω)) (by
    rw [div_pow, hpow, div_self (pow_ne_zero N (y i).ne_zero)])
  have h := F.mul_mem (hD hratio) (hF i)
  rw [div_mul_cancel₀ _ (y i).ne_zero] at h
  exact h

end Q484.Mixed
