import Q484.Local.WholeRank

namespace Q484.Local

variable {F K I : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]

/-- The two greedy partitions may be unrelated. The same bound controls
the rank used in the lift and the multiplier in each archimedean bound. -/
theorem wholeBudget (σ : F →+* K) (π : Equiv.Perm I)
    (A V U lift : Matrix I I F) (original sample : Matrix I I K)
    (unused n c : ℕ) (hu : (A.map σ - original).rank ≤ unused)
    (hV : (1 - V).rank * n ≤ 2 * c * Fintype.card I)
    (hU : (1 - U).rank * n ≤ 2 * c * Fintype.card I)
    (B : ℝ) (hB : 0 ≤ B) :
    let E := (A * V).map σ - original + sample * (1 - (waveShear π U).map σ)
    (lift.map σ).rank ≤ E.rank →
    (∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ (E.rank : ℝ) * B) →
    (lift.map σ).rank * n ≤ unused * n + 4 * c * Fintype.card I ∧
    ∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ * n ≤
      ((unused : ℝ) * n + 4 * c * Fintype.card I) * B := by
  intro E hr ha
  have h : E.rank * n ≤ unused * n + 4 * c * Fintype.card I := by
    refine (Nat.mul_le_mul_right n (whole_both_rank σ π A V U original sample unused hu)).trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    refine (Nat.add_le_add (Nat.add_le_add le_rfl hV) hU).trans ?_
    exact le_of_eq (by ring)
  refine ⟨(Nat.mul_le_mul_right n hr).trans h, ?_⟩
  intro i j τ
  have hc : (E.rank : ℝ) * n ≤ (unused : ℝ) * n + 4 * c * Fintype.card I := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right (ha i j τ) (Nat.cast_nonneg n)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc hB

end Q484.Local
