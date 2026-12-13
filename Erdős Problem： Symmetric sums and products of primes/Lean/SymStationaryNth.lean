import SymStationaryBounds
open Finset Filter
namespace SymPrime

theorem nth_moment (hpr : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ C*n*Real.log n) (j : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ k ∈ Ico N (2*N), |((Nat.nth Nat.Prime (((k:ℤ)+j).toNat - 1) : ℝ) - Nat.nth Nat.Prime (k-1))/Real.log N|) ≤ (N:ℝ)*C := by
  have m : Monotone (fun n : ℕ => (Nat.nth Nat.Prime (n-1) : ℝ)) := by
    intro n l h
    exact Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (Nat.sub_le_sub_right h 1))
  refine coordinate_bound (fun n => (Nat.nth Nat.Prime (n-1) : ℝ)) m (fun _ => Nat.cast_nonneg _) ?_ j
  obtain ⟨C,hC,h⟩ := hpr
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  exact le_trans (Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
    (Nat.sub_le n 1))) hn
#print axioms nth_moment
end SymPrime
