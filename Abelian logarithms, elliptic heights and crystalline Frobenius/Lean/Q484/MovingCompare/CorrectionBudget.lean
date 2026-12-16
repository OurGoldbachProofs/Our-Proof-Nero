import Q484.MovingCompare.StreamCap
namespace Q484.MovingCompare

/-- A singleton remainder is counted as a group. -/
theorem correction_budget {G D : Type} [Fintype G] [Fintype D] {n c rows : ℕ}
    (R : ℝ) (hR : R^31 ≤ (n : ℝ))
    (hgroup : Fintype.card G * n ≤ 2 * rows) :
    ((∑ _g : G, c * Fintype.card D : ℕ) : ℝ) * R^31 ≤
      ((rows * Fintype.card D : ℕ) : ℝ) * (2 * (c : ℝ)) := by
  have h : (Fintype.card G : ℝ) * n ≤ 2 * (rows : ℝ) := by exact_mod_cast hgroup
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_mul]
  calc
    _ ≤ (Fintype.card G : ℝ) * (c * (Fintype.card D : ℝ)) * n :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = (Fintype.card G : ℝ) * n * (c * (Fintype.card D : ℝ)) := by ring
    _ ≤ 2 * (rows : ℝ) * (c * (Fintype.card D : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem corrected_cap {dim cap pad : ℕ} {R B B₁ B₂ : ℝ}
    (hall : ∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
      (∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (word.length:ℝ) ≤ B₂ * R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap)
    {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ)
    (hm : ∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * B)
    (hc : ∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * B)
    (hl : (word.length:ℝ) ≤ B₂ * R) {r : ℕ} (hb : 0 ≤ B₁)
    (hr : (r:ℝ) * R^31 ≤ dim * B₁) :
    (word.map (fun a => model a + r)).sum ≤ cap ∧
    ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap := by
  apply hall _ _ _ _ _ hl
  · intro a ha
    rw [Nat.cast_add,add_mul,mul_add]
    exact add_le_add (hm a ha) hr
  · intro a ha
    exact (hc a ha).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (by positivity))

end Q484.MovingCompare
