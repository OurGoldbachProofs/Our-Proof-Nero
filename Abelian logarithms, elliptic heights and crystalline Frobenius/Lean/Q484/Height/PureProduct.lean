import Mathlib

namespace Q484.Height

/- FW Lemma 4.1, applied to two independent pure coordinates. In the
jet application the elements are multiplication operators in a common
truncated algebra, acting on the same monomial space. -/
theorem pureProduct_error {E : Type*} [NormedRing E]
    (a b x y : E) (M N ε δ : ℝ)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N)
    (hx : ‖x - a‖ ≤ ε) (hy : ‖y - b‖ ≤ δ) :
    ‖x * y - a * b‖ ≤ ε * (N + δ) + M * δ := by
  have hM := (norm_nonneg _).trans ha
  have hY : ‖y‖ ≤ N + δ := by
    calc
      _ = ‖b + (y - b)‖ := by rw [add_comm b, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb hy)
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hx hY (norm_nonneg _) ((norm_nonneg _).trans hx)))
    ((norm_mul_le _ _).trans (mul_le_mul ha hy (norm_nonneg _) hM)))

theorem pureProduct_grid {I J E : Type*} [Fintype I] [Fintype J] [NormedRing E]
    (s : Finset I) (t : Finset J) (a x : I → E) (b y : J → E)
    (M N ε δ : ℝ)
    (left : ∀ i ∉ s, ‖a i‖ ≤ M ∧ ‖x i - a i‖ ≤ ε)
    (right : ∀ j ∉ t, ‖b j‖ ≤ N ∧ ‖y j - b j‖ ≤ δ) :
    ∃ bad : Finset (I × J),
      bad.card + s.card * t.card =
        s.card * Fintype.card J + Fintype.card I * t.card ∧
      ∀ z ∉ bad, ‖x z.1 * y z.2 - a z.1 * b z.2‖ ≤ ε * (N + δ) + M * δ := by
  classical
  refine ⟨(s ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ t), ?_, ?_⟩
  · have h : (s ×ˢ (Finset.univ : Finset J)) ∩ (Finset.univ ×ˢ t) = s ×ˢ t := by
      ext z
      simp
    have eq := Finset.card_union_add_card_inter (s ×ˢ Finset.univ) (Finset.univ ×ˢ t)
    rw [h] at eq
    simpa only [Finset.card_product, Finset.card_univ] using eq
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
      true_and, not_or] at hz
    exact pureProduct_error _ _ _ _ _ _ _ _ (left _ hz.1).1 (right _ hz.2).1
      (left _ hz.1).2 (right _ hz.2).2

theorem pureProduct_absorb {M N ε target : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (budget : ε * (M + N + 1) ≤ target) :
    ε * (N + ε) + M * ε ≤ target := by
  nlinarith [mul_le_mul_of_nonneg_left he' he]

theorem pureProduct_character {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (χ : AddChar (G × H) ℂ) (g : G) (h : H) :
    χ (g, h) = χ (g, 0) * χ (0, h) := by
  rw [← AddChar.map_add_eq_mul]
  simp

/-- Both lifts may use the same marked coordinates. -/
theorem pureProduct_shared {I E : Type*} [NormedRing E]
    (s t : Finset I) (a x b y : I → E) (M N ε δ : ℝ)
    (left : ∀ i ∉ s, ‖a i‖ ≤ M ∧ ‖x i - a i‖ ≤ ε)
    (right : ∀ i ∉ t, ‖b i‖ ≤ N ∧ ‖y i - b i‖ ≤ δ) :
    ∃ bad : Finset I, bad.card ≤ s.card + t.card ∧
      ∀ i ∉ bad, ‖x i * y i - a i * b i‖ ≤ ε * (N + δ) + M * δ := by
  classical
  refine ⟨s ∪ t, Finset.card_union_le _ _, ?_⟩
  intro i hi
  rw [Finset.mem_union, not_or] at hi
  exact pureProduct_error _ _ _ _ _ _ _ _ (left _ hi.1).1 (right _ hi.2).1
    (left _ hi.1).2 (right _ hi.2).2

end Q484.Height
