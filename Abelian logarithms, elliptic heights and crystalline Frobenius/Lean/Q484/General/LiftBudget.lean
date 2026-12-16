import Q484.Local.WholeRank
namespace Q484.General
open Q484.Local
variable {F K X : Type} [Field F] [Field K] [Fintype X] [DecidableEq X]

theorem lift_budget (σ : F →+* K) (π : Equiv.Perm X)
    (A correction lift : Matrix X X F) (original sample : Matrix X X K)
    {n rows unused liftRank : ℕ} (hn : 0 < n)
    (hu : (A.map σ - original).rank ≤ unused)
    (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hcost : unused * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    {B : ℝ} (hb : 0 ≤ B) :
    let residual := A.map σ - original + sample * (1 - (waveShear π correction).map σ)
    (lift.map σ).rank ≤ residual.rank →
    (∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ (residual.rank : ℝ) * B) →
    (lift.map σ).rank ≤ liftRank ∧
      ∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ (liftRank : ℝ) * B := by
  intro residual hr harch
  have h : residual.rank ≤ liftRank := by
    refine (whole_error_rank σ π A correction original sample).trans ?_
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_right n hu) hcorrection).trans hcost
  exact ⟨hr.trans h, fun i j τ => (harch i j τ).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb)⟩
end Q484.General
