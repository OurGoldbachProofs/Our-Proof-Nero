import Mathlib

namespace Q484.Curve

private theorem simple_stacked_arithmetic (c m n b : ℕ)
    (h : m * (c * n ^ 2) + 2 ≤ c * (n * (b * n))) :
    2 ≤ c * (b * n - m * n) := by
  have hdiff : 2 ≤ c * (b * n - m * n) * n := by
    rw [Nat.mul_sub, Nat.sub_mul]
    rw [show c * (b * n) * n = c * (n * (b * n)) by ring,
      show c * (m * n) * n = m * (c * n ^ 2) by ring]
    omega
  rw [← Nat.sub_mul, ← mul_assoc] at hdiff ⊢
  obtain _ | _ | n := n
  · simp at hdiff
  · simpa using hdiff
  · have hp : 0 < c * (b - m) := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh] at hdiff
      simp at hdiff
    exact le_trans (show 2 ≤ n + 2 by omega)
      (Nat.le_mul_of_pos_left _ hp)

theorem simple_stacked_bound (m n d e : Unit → ℕ) (σ : Unit → Type*)
    [∀ i, Fintype (σ i)] (a s : (Σ i, σ i) → ℕ) (b g rank : ℕ)
    (he : e () = 1) (ha : ∀ j, a j = b * n j.1)
    (hd : ∀ i, d i = ∑ v, n i * a ⟨i,v⟩)
    (hg : g = ∑ i, e i * d i)
    (hr : rank = m () * (Fintype.card (σ ()) * n () ^ 2))
    (hgap : rank + 2 ≤ g)
    (hs : ∀ j, 0 < n j.1 → 0 < a j → 1 ≤ s j) :
    2 ≤ ∑ j, s j * (a j - m j.1 * n j.1) := by
  have hg' : g = Fintype.card (σ ()) * (n () * (b * n ())) := by
    simp [hg,he,hd,ha]
  rw [hr,hg'] at hgap
  calc
    2 ≤ Fintype.card (σ ()) * (b * n () - m () * n ()) :=
      simple_stacked_arithmetic _ _ _ _ hgap
    _ = ∑ j : Σ i, σ i, (a j - m j.1 * n j.1) := by
      rw [Fintype.sum_sigma]
      simp [ha]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hn : n j.1 = 0
      · simp [ha,hn]
      by_cases hz : a j = 0
      · simp [hz]
      exact Nat.le_mul_of_pos_left _ (hs j (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hz))

end Q484.Curve

