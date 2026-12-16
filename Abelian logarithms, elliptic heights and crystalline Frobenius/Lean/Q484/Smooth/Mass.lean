import Q484.Tensor.Chain

namespace Q484.Smooth

variable {s : ℕ}

/-- Exact mass of the error in a retained column after all bit tests. -/
theorem smoothWordMass (p : Fin s → Bool → ℝ) (y : Fin s → Bool) (ε : ℝ)
    (hn : ∀ i b, 0 ≤ p i b) (hs : ∀ i, p i false + p i true = 1)
    (he : ∀ i, 1 - p i (y i) ≤ ε) :
    (∑ x : Fin s → Bool, |(∏ i, p i (x i)) - (if x = y then 1 else 0)|) ≤
      2 * s * ε := by
  classical
  have hu : ∀ i b, p i b ≤ 1 := by
    intro i b
    cases b <;> linarith [hs i, hn i true, hn i false]
  have hm : ∑ x : Fin s → Bool, ∏ i, p i (x i) = 1 := by
    rw [← Fintype.prod_sum]
    have h : ∀ i, ∑ b, p i b = 1 := by
      intro i
      rw [Fintype.sum_bool]
      linarith [hs i]
    simp only [h, Finset.prod_const_one]
  have hy : (∏ i, p i (y i)) ≤ 1 := Finset.prod_le_one₀
    (fun i _ => hn i _) (fun i _ => hu i _)
  have hb := Q484.Tensor.chainWrongMass Finset.univ (fun i => p i (y i)) ε
    (fun i => hn i _) (fun i => hu i _) he
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  calc
    _ = ∑ x : Fin s → Bool, ((∏ i, p i (x i)) +
        (if x = y then 1 - 2 * ∏ i, p i (y i) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = y
      · subst x
        rw [if_pos rfl, if_pos rfl, abs_of_nonpos (sub_nonpos.mpr hy)]
        ring
      · rw [if_neg hx, if_neg hx, sub_zero, add_zero,
          abs_of_nonneg (Finset.prod_nonneg (fun i _ => hn i _))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, hm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith

/-- Sum over the entire retained array, including its data index. -/
theorem smoothArrayMass {D : Type*} [Fintype D]
    (p : D → (Fin s → Bool) → Fin s → Bool → ℝ) (ε : ℝ)
    (hn : ∀ d y i b, 0 ≤ p d y i b)
    (hs : ∀ d y i, p d y i false + p d y i true = 1)
    (he : ∀ d y i, 1 - p d y i (y i) ≤ ε) :
    (∑ d, ∑ y : Fin s → Bool, ∑ x : Fin s → Bool,
      |(∏ i, p d y i (x i)) - (if x = y then 1 else 0)|) ≤
      2 ^ (s + 1) * (Fintype.card D : ℝ) * s * ε := by
  calc
    _ ≤ ∑ _d : D, ∑ _y : Fin s → Bool, 2 * (s : ℝ) * ε :=
      Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun y _ =>
        smoothWordMass (p d y) y ε (hn d y) (hs d y) (he d y)
    _ = _ := by
      simp [pow_succ]
      <;> ring

end Q484.Smooth

