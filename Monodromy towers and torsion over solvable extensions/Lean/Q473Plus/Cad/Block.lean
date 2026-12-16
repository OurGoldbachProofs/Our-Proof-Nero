import Mathlib

namespace Q473Plus.Cad

variable {G Γ : Type*} [Group G] [Group Γ]

/-- Restrict a specialised configuration group to the block stabiliser,
then project to the chosen block. -/
def blockImage (S : Subgroup G) (π : S →* Γ) (H : Subgroup G) : Subgroup Γ :=
  (H.comap S.subtype).map π

theorem blockImage_index_dvd (S : Subgroup G) (π : S →* Γ) (H : Subgroup G) :
    (blockImage S π H).index ∣ (H.comap S.subtype).index * π.range.index := by
  have hle : blockImage S π H ≤ π.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  rw [← Subgroup.relIndex_mul_index hle]
  apply Nat.mul_dvd_mul_right
  change ((blockImage S π H).comap π.range.subtype).index ∣ _
  rw [← Subgroup.index_comap_of_surjective _ π.rangeRestrict_surjective]
  apply Subgroup.index_dvd_of_le
  intro x hx
  exact Subgroup.mem_map_of_mem π hx

theorem blockImage_finiteIndex (S : Subgroup G) (π : S →* Γ) (H : Subgroup G)
    [H.FiniteIndex] [π.range.FiniteIndex] : (blockImage S π H).FiniteIndex := by
  have hi : (H.comap S.subtype).FiniteIndex := by infer_instance
  rw [Subgroup.finiteIndex_iff] at hi ⊢
  intro hz
  have hd := blockImage_index_dvd S π H
  rw [hz, zero_dvd_iff] at hd
  exact mul_ne_zero hi (Subgroup.finiteIndex_iff.mp (inferInstance : π.range.FiniteIndex)) hd

/-- Each configuration representative contributes at most one candidate per block.
The conjugators may depend on the point. -/
theorem finite_block_representatives {ι X : Type*} [Finite ι]
    (S : ι → Subgroup G) (π : ∀ i, S i →* Γ)
    (R : Set (Subgroup G)) (hR : R.Finite) (U : X → Subgroup Γ)
    (h : ∀ x, ∃ H ∈ R, ∃ i, ∃ γ : Γ,
      U x = (blockImage (S i) (π i) H).map (MulAut.conj γ).toMonoidHom) :
    ∃ T : Set (Subgroup Γ), T.Finite ∧ ∀ x, ∃ K ∈ T, ∃ γ : Γ,
      U x = K.map (MulAut.conj γ).toMonoidHom := by
  let f : Subgroup G × ι → Subgroup Γ := fun p => blockImage (S p.2) (π p.2) p.1
  refine ⟨f '' (R ×ˢ Set.univ), (hR.prod Set.finite_univ).image f, ?_⟩
  intro x
  obtain ⟨H, hH, i, γ, heq⟩ := h x
  exact ⟨f (H, i), ⟨(H, i), ⟨hH, Set.mem_univ i⟩, rfl⟩, γ, heq⟩

end Q473Plus.Cad

