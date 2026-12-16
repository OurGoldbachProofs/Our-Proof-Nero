import Mathlib

namespace Q484.Stopping

open Finset
open scoped Classical

/-- L1244. Translation by one mover injects the stabilizer into its complement. -/
theorem linear_half_move {G K V : Type*} [Group G] [Fintype G] [Field K]
    [AddCommGroup V] [Module K V] (W : Submodule K V) (ρ : G →* (V ≃ₗ[K] V))
    (h : ∃ g : G, W.map (ρ g).toLinearMap ≠ W) :
    (univ : Finset G).card ≤ 2 * (univ.filter (fun g : G => W.map (ρ g).toLinearMap ≠ W)).card := by
  obtain ⟨a, ha⟩ := h
  have hi : (univ.filter (fun g : G => W.map (ρ g).toLinearMap = W)).card ≤
      (univ.filter (fun g : G => W.map (ρ g).toLinearMap ≠ W)).card := by
    apply card_le_card_of_injOn (fun g => a * g)
    · intro g hg
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change W.map (ρ (a * g)).toLinearMap ≠ W
      rw [map_mul]
      change W.map ((ρ a).toLinearMap.comp (ρ g).toLinearMap) ≠ W
      have he : W.map ((ρ a).toLinearMap.comp (ρ g).toLinearMap) =
          (W.map (ρ g).toLinearMap).map (ρ a).toLinearMap := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨ρ g y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, rfl⟩
      rw [he, (mem_filter.mp hg).2]
      exact ha
    · intro g _ k _ he
      exact mul_left_cancel he
  have ht := card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun g => W.map (ρ g).toLinearMap = W)
  simp only [ne_eq] at hi ⊢
  omega

end Q484.Stopping
