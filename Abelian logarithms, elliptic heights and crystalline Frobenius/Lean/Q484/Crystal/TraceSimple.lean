import Mathlib

namespace Q484.Crystal
open IntermediateField Module

theorem trace_simple {L U H : Type*} [Field L] [Field U] [Algebra L U]
    [Group H] [Finite H] [MulSemiringAction H U] [SMulCommClass H L U] [FaithfulSMul H U]
    (D : Submodule L U)
    (invariant : ∀ u ∈ D, ∀ h : H, h • u = u)
    (degree : ∀ u ∈ D, (¬ ∃ b : L, u = algebraMap L U b) →
      0 < finrank (adjoin L ({u} : Set U)) U ∧
      finrank (adjoin L ({u} : Set U)) U ≤ Nat.card H)
    (genus : ∀ u : U, adjoin L ({u} : Set U) ≠
      FixedPoints.intermediateField (F := L) (E := U) H)
    (u : U) (hu : u ∈ D) : ∃ b : L, u = algebraMap L U b := by
  by_contra h
  obtain ⟨hp,hb⟩ := degree u hu h
  have : FiniteDimensional (adjoin L ({u} : Set U)) U := Module.finite_of_finrank_pos hp
  apply genus u
  apply eq_of_le_of_finrank_le'
  · exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (invariant u hu))
  · let := Fintype.ofFinite H
    have hfix : finrank (FixedPoints.intermediateField (F := L) (E := U) H) U = Nat.card H := by
      rw [Nat.card_eq_fintype_card]
      exact FixedPoints.finrank_eq_card H U
    rw [hfix]
    exact hb

end Q484.Crystal

