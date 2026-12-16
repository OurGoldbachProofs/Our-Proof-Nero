import Mathlib

namespace Q484.MovingCompare

theorem pad_word {Ξ : Type} (word : List Ξ) (cost : Ξ → ℕ)
    {padding X : ℕ} {R C C' : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcost : ∀ a ∈ word, (cost a : ℝ) * R^31 ≤ X * C)
    (hlen : (word.length : ℝ) ≤ C' * R) (hpad : (padding : ℝ) * R^30 ≤ X) :
    (((if word.isEmpty then padding else 0) + (word.map cost).sum : ℕ) : ℝ) *
      R^30 ≤ X * (1+C*C') := by
  have hs : ((word.map cost).sum : ℝ) * R^31 ≤ word.length * ((X : ℝ) * C) := by
    clear hlen
    induction word with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      rw [add_comm ((cost a : ℝ) * R^31)]
      exact add_le_add (ih (fun z hz => hcost z (List.mem_cons_of_mem _ hz)))
        (hcost a (by simp))
  have ht : ((word.map cost).sum : ℝ) * R^30 ≤ (X : ℝ) * (C*C') := by
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc, ← pow_succ]
    refine hs.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  have hp : ((if word.isEmpty then padding else 0 : ℕ) : ℝ) * R^30 ≤ X := by
    split
    · exact hpad
    · simp
  rw [Nat.cast_add, add_mul, mul_add, mul_one]
  exact add_le_add hp ht

end Q484.MovingCompare
