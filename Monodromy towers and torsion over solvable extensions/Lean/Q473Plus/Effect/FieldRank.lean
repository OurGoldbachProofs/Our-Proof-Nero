import Mathlib

namespace Q473Plus.Effect.Atlas

variable {k : Type*} [Field k] [CharZero k]

theorem rank_empty_eq (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k) :
    Module.rank (IntermediateField.adjoin ℚ (∅ : Set k)) K = Module.rank ℚ K := by
  have h : Module.rank ℚ (IntermediateField.adjoin ℚ (∅ : Set k)) = 1 := by
    rw [IntermediateField.adjoin_empty, IntermediateField.rank_bot]
  have ht := rank_mul_rank ℚ (IntermediateField.adjoin ℚ (∅ : Set k)) K
  rw [h, one_mul] at ht
  exact ht

theorem rank_empty_le (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] {σ : ℕ} (hk : Module.finrank ℚ K ≤ σ) :
    Module.rank (IntermediateField.adjoin ℚ (∅ : Set k)) K ≤ σ := by
  rw [rank_empty_eq, ← Module.finrank_eq_rank]
  exact_mod_cast hk

theorem rank_empty_le_of_tower
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    (L : Type*) [Field L] [CharZero L] [Algebra L K] [IsScalarTower ℚ L K]
    [FiniteDimensional ℚ L] [FiniteDimensional L K]
    {Γ : Type*} {e σ : ℕ}
    (hL : Module.finrank ℚ L ≤ e) (hK : Module.finrank L K ≤ Nat.card Γ)
    (hσ : e * Nat.card Γ ≤ σ) :
    Module.rank (IntermediateField.adjoin ℚ (∅ : Set k)) K ≤ σ := by
  letI : FiniteDimensional ℚ K := Module.Finite.trans L K
  apply rank_empty_le K
  rw [← Module.finrank_mul_finrank ℚ L K]
  exact (Nat.mul_le_mul hL hK).trans hσ

end Q473Plus.Effect.Atlas
