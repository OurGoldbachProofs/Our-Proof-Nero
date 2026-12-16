import Mathlib
namespace Q473Plus.Lie

variable (p : ℕ) [Fact p.Prime]

theorem factorials_cost (m : List ℕ) :
    (m.map Nat.factorial).prod ≠ 0 ∧
      multiplicity p (m.map Nat.factorial).prod ≤ m.sum := by
  induction m with
  | nil => simp
  | cons a m ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_ne_zero (Nat.factorial_ne_zero _) ih.1, ?_⟩
    rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) ih.1]
    exact Nat.add_le_add (multiplicity_factorial_le p a) ih.2

/-- The logarithm contributes k, the Dynkin projection contributes j,
and the exponential factors contribute the factorials of the word lengths. -/
theorem word_cost (m : List ℕ) {j k : ℕ} (hj : m.sum = j)
    (hk : 0 < k) (hkj : k ≤ j) :
    multiplicity p (j * k * (m.map Nat.factorial).prod) ≤ 3*j := by
  have hj' : j ≠ 0 := by omega
  obtain ⟨hn,he⟩ := factorials_cost p m
  rw [Nat.multiplicity_mul (mul_ne_zero hj' hk.ne') hn, Nat.multiplicity_mul hj' hk.ne']
  have h₁ := (multiplicity_le_nat_log (p := p) j).trans (Nat.log_le_self p j)
  have h₂ := (multiplicity_le_nat_log (p := p) k).trans (Nat.log_le_self p k)
  omega

theorem word_decay (m : List ℕ) {j k : ℕ} (hj : m.sum = j)
    (hk : 0 < k) (hkj : k ≤ j) (h : 3 ≤ j) :
    j + multiplicity p (j * k * (m.map Nat.factorial).prod) ≤ 12*(j-2) := by
  have := word_cost p m hj hk hkj
  omega

end Q473Plus.Lie
