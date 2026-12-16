import Q473Plus.Volume.FreeCuts

namespace Q473Plus.Volume

/-- The winding lattice is abelian. Its monodromy target can be nonabelian. -/
theorem winding_cuts {L G : Type} [CommGroup L] [Group.FG L] [Group G]
    (ρ : L →* G) :
    ∃ (J : Type) (_ : Fintype J) (c : J → L →* Multiplicative ℤ),
      ∀ x, IsOfFinOrder (ρ x) ↔ ∀ j, (c j x).toAdd = 0 := by
  obtain ⟨J, fj, c, detect⟩ := free_cuts (L ⧸ ρ.ker)
  let q := QuotientGroup.mk' ρ.ker
  refine ⟨J, fj, fun j => (c j).comp q, fun x => ?_⟩
  change IsOfFinOrder (ρ x) ↔ ∀ j, (c j (q x)).toAdd = 0
  rw [← detect, isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  apply exists_congr
  intro n
  rw [← map_pow, ← map_pow]
  exact and_congr_right fun _ => (QuotientGroup.eq_one_iff (N := ρ.ker) (x ^ n)).symm

theorem winding_ray_cuts {L G I : Type} [CommGroup L] [Group.FG L] [Group G]
    [Fintype I] (ρ : L →* G) (T : I → L) :
    ∃ (J : Type) (_ : Fintype J) (coeff : J → I → ℤ),
      ∀ w : I → ℕ, IsOfFinOrder (ρ (∏ i, T i ^ w i)) ↔
        ∀ j, (∑ i, (w i : ℤ) * coeff j i) = 0 := by
  obtain ⟨J, fj, c, detect⟩ := free_cuts (L ⧸ ρ.ker)
  let q := QuotientGroup.mk' ρ.ker
  refine ⟨J, fj, fun j i => (c j (q (T i))).toAdd, fun w => ?_⟩
  rw [← finite_ray_iff_free_cuts c detect (fun i => q (T i)) w]
  have h (x : L) : IsOfFinOrder (ρ x) ↔ IsOfFinOrder (q x) := by
    rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
    apply exists_congr
    intro n
    rw [← map_pow, ← map_pow]
    exact and_congr_right fun _ => (QuotientGroup.eq_one_iff (N := ρ.ker) (x ^ n)).symm
  rw [h, map_prod]
  simp only [map_pow]

end Q473Plus.Volume
