import Mathlib

namespace Q484.Crystal

open IntermediateField Module

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

theorem traceQuotient_of_finrank (X Y : F) (L : IntermediateField k F)
    (hX : X ∈ L) (hY : Y ∈ L) (m : ℕ) (hm : 0 < m)
    (hL : finrank L F = m)
    (dX : finrank (adjoin k ({X} : Set F)) F = 2 * m)
    (dY : finrank (adjoin k ({Y} : Set F)) F = 3 * m) :
    adjoin k ({X, Y} : Set F) = L := by
  have hx : adjoin k ({X} : Set F) ≤ adjoin k ({X, Y} : Set F) :=
    adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      subset_adjoin _ _ (by simp)
  have hy : adjoin k ({Y} : Set F) ≤ adjoin k ({X, Y} : Set F) :=
    adjoin_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      subset_adjoin _ _ (by simp)
  have dx := finrank_dvd_of_le_left hx
  have dy := finrank_dvd_of_le_left hy
  rw [dX] at dx
  rw [dY] at dy
  have hd := Nat.dvd_sub dy dx
  rw [show 3 * m - 2 * m = m by omega] at hd
  have : FiniteDimensional (adjoin k ({X, Y} : Set F)) F :=
    Module.finite_of_finrank_pos (Nat.pos_of_dvd_of_pos hd hm)
  apply eq_of_le_of_finrank_le'
  · refine adjoin_le_iff.mpr ?_
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hX
    · rw [Set.mem_singleton_iff.mp hz]
      exact hY
  · rw [hL]
    exact Nat.le_of_dvd hm hd

theorem traceQuotient (H : Type*) [Group H] [Finite H]
    [MulSemiringAction H F] [SMulCommClass H k F] [FaithfulSMul H F]
    (X Y : F) (hX : ∀ g : H, g • X = X) (hY : ∀ g : H, g • Y = Y)
    (dX : finrank (adjoin k ({X} : Set F)) F = 2 * Nat.card H)
    (dY : finrank (adjoin k ({Y} : Set F)) F = 3 * Nat.card H) :
    adjoin k ({X, Y} : Set F) = FixedPoints.intermediateField (F := k) (E := F) H := by
  let := Fintype.ofFinite H
  refine traceQuotient_of_finrank k X Y _ hX hY (Nat.card H) Nat.card_pos ?_ dX dY
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H F

end Q484.Crystal

