import Mathlib

namespace Q484.Criterion

open MvPolynomial

/-- A bounded integral anchor for the polynomial in §5. -/
theorem finiteAnchor {ι K : Type*} [Finite ι] [Field K] [CharZero K]
    (f : MvPolynomial ι K) (r : ℕ) (hr : f.totalDegree ≤ r) (hf : f ≠ 0) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ r) ∧ eval (fun i => (a i : K)) f ≠ 0 := by
  classical
  let grid := (Finset.range (r + 1)).image (fun n : ℕ => (n : K))
  have hcard : grid.card = r + 1 := by
    unfold grid
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  by_contra! h
  apply hf
  apply eq_zero_of_eval_zero_at_prod_finset f (fun _ => grid)
  · intro i
    rw [hcard]
    exact Nat.lt_succ_of_le (le_trans (by apply degreeOf_le_totalDegree) hr)
  · intro x hx
    have hex : ∀ i, ∃ n : ℕ, n ≤ r ∧ (n : K) = x i := by
      intro i
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hx i)
      exact ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hn), he⟩
    choose a ha he using hex
    rw [← funext he]
    exact h a ha

end Q484.Criterion
