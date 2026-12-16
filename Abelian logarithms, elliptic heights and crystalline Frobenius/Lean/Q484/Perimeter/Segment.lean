import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter

open Q484.Spectral

private theorem scaled_length {a b x : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h₁ : a.1 - x.1 = t * (a.1 - b.1))
    (h₂ : a.2 - x.2 = t * (a.2 - b.2)) :
    cartesianLength a x = t * cartesianLength a b := by
  unfold cartesianLength
  rw [h₁, h₂, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht]

/-- Distances from the two endpoints add up to the full Euclidean length. -/
theorem cartesianLength_segment {a b x : ℝ × ℝ} (hx : x ∈ segment ℝ a b) :
    cartesianLength a x + cartesianLength b x = cartesianLength a b := by
  obtain ⟨r, s, hr, hs, hsum, rfl⟩ := hx
  have hleft : cartesianLength a (r • a + s • b) = s * cartesianLength a b := by
    apply scaled_length hs
    · change a.1 - (r * a.1 + s * b.1) = s * (a.1 - b.1)
      linear_combination -a.1 * hsum
    · change a.2 - (r * a.2 + s * b.2) = s * (a.2 - b.2)
      linear_combination -a.2 * hsum
  have hright : cartesianLength b (r • a + s • b) = r * cartesianLength b a := by
    apply scaled_length hr
    · change b.1 - (r * a.1 + s * b.1) = r * (b.1 - a.1)
      linear_combination -b.1 * hsum
    · change b.2 - (r * a.2 + s * b.2) = r * (b.2 - a.2)
      linear_combination -b.2 * hsum
  have hsymm : cartesianLength b a = cartesianLength a b := by
    unfold cartesianLength
    apply congrArg Real.sqrt
    ring
  rw [hleft, hright, hsymm, ← add_mul, add_comm s r, hsum, one_mul]

/-- Appendix B.2. Inserting a point of a segment costs zero, including
the case in which the two endpoints coincide. -/
theorem segment_insert_eq {Δ : Set (ℝ × ℝ) → ℝ}
    (mono : ∀ {V W : Set (ℝ × ℝ)}, V.Finite → W.Finite → V ⊆ W → Δ V ≤ Δ W)
    (tri : ∀ a b x, 2 * Δ {a,b,x} ≤
      cartesianLength a b + cartesianLength a x + cartesianLength b x)
    (inc : ∀ {V : Set (ℝ × ℝ)} {a b x}, V.Finite → a ∈ V → b ∈ V → a ≠ b →
      Δ (insert x V) - Δ V ≤ Δ {a,b,x} - cartesianLength a b)
    {V : Set (ℝ × ℝ)} {a b x} (hV : V.Finite) (ha : a ∈ V) (hb : b ∈ V)
    (hx : x ∈ segment ℝ a b) : Δ (insert x V) = Δ V := by
  by_cases hab : a = b
  · subst b
    obtain ⟨r, s, _, _, hsum, rfl⟩ := hx
    rw [← add_smul, hsum, one_smul, Set.insert_eq_of_mem ha]
  apply le_antisymm _ (mono hV (hV.insert x) (Set.subset_insert _ _))
  linarith only [inc (x := x) hV ha hb hab, tri a b x, cartesianLength_segment hx]

end Q484.Perimeter
