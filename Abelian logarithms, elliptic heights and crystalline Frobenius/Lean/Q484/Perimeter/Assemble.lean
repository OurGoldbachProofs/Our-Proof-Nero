import Q484.Perimeter.Insert
import Q484.Perimeter.Integration
import Q484.Perimeter.Limits
import Q484.Perimeter.External

namespace Q484.Perimeter
open Q484.Spectral

/-- The two-reader estimate only has to be tested with three distinct
participants, with the third site outside the old set. -/
theorem extend_increment {price : Set (ℝ × ℝ) → ℝ}
    (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → price s ≤ price t)
    (pair : ∀ a b, price {a,b} = cartesianLength a b)
    (tri : ∀ a b x, 2 * price {a,b,x} ≤
      cartesianLength a b + cartesianLength a x + cartesianLength b x)
    (inc : ∀ {s : Set (ℝ × ℝ)} {a b x}, s.Finite → a ∈ s → b ∈ s → a ≠ b → x ∉ s →
      price (insert x s) - price s ≤ price {a,b,x} - cartesianLength a b)
    {s : Set (ℝ × ℝ)} {a b x} (hs : s.Finite) (ha : a ∈ s) (hb : b ∈ s) :
    price (insert x s) - price s ≤ price {a,b,x} - cartesianLength a b := by
  by_cases hx : x ∈ s
  · rw [Set.insert_eq_of_mem hx, sub_self, sub_nonneg, ← pair]
    apply mono (by simp) (by simp)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    tauto
  by_cases hab : a = b
  · subst b
    have hz : cartesianLength a a = 0 := by simp [cartesianLength]
    rw [Set.insert_eq_of_mem (show a ∈ ({a,x} : Set (ℝ × ℝ)) from Set.mem_insert _ _),
      pair, hz, sub_zero]
    by_cases h : ∃ c ∈ s, a ≠ c
    · obtain ⟨c,hc,hn⟩ := h
      have hsmall : price {c,x} ≤ price {a,c,x} :=
        mono (by simp) (by simp) (Set.subset_insert _ _)
      rw [pair] at hsmall
      linarith only [hsmall, tri a c x, inc (x := x) hs ha hc hn hx]
    · have he : s = {a} := by
        apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr ha)
        intro y hy
        exact Set.mem_singleton_iff.mpr (by by_contra hn; exact h ⟨y,hy,Ne.symm hn⟩)
      have hsingle : price {a} = 0 := by simpa using (pair a a).trans hz
      have swap : ({x,a} : Set (ℝ × ℝ)) = {a,x} := by ext; simp [or_comm]
      rw [he, hsingle, sub_zero, swap, pair]
  exact inc hs ha hb hab hx

/-- Appendix B.2, geometric part. Insertion is derived from the two
supporting lines, with no separate polygon decomposition premise. -/
theorem flat_of_finite_tests {price : Set (ℝ × ℝ) → ℝ}
    (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → price s ≤ price t)
    (pair : ∀ a b, price {a,b} = cartesianLength a b)
    (tri : ∀ a b x, 2 * price {a,b,x} ≤
      cartesianLength a b + cartesianLength a x + cartesianLength b x)
    (tests : ∀ {s : Set (ℝ × ℝ)} {a b x}, s.Finite → a ∈ s → b ∈ s → a ≠ b → x ∉ s →
      ∀ m q : ℕ, 2 ≤ m → 2 ≤ q →
      (m : ℝ) * Real.log q * (price (insert x s) + cartesianLength a b) ≤
        (m : ℝ) * Real.log q * price s +
        ((m : ℝ) * Real.log (7 * q) + Real.log (7 * m * (q : ℝ)^2)) * price {a,b,x}) :
    ExternalFlatPrice price := by
  intro s hs ns
  refine price_eq_perimeter price mono tri (extend_increment mono pair tri ?_)
    pair expand_insert hs ns
  intro t a b x ht ha hb hn hx
  exact twoReaderLimit (C := 7) (by norm_num) (tests ht ha hb hn hx)

end Q484.Perimeter
