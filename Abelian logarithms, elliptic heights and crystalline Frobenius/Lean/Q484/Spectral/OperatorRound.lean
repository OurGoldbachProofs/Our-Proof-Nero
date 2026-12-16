import Mathlib

namespace Q484.Spectral
open scoped Matrix.Norms.Operator

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Appending a rectangular factor to an already rounded product. -/
theorem opRound_step (A B : Matrix ι κ ℂ) (X Y : Matrix κ μ ℂ)
    (M δ : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ δ) (n : ℕ)
    (ha : ‖A‖ ≤ M) (he : ‖A - B‖ ≤ δ) (hy : ‖Y‖ ≤ M ^ (n+1))
    (hx : ‖X - Y‖ ≤ (n+1 : ℝ) * M ^ n * δ) :
    ‖A * X - B * Y‖ ≤ (n+2 : ℝ) * M ^ (n+1) * δ := by
  rw [show A * X - B * Y = A * (X - Y) + (A - B) * Y by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  apply (norm_add_le _ _).trans
  refine (add_le_add ((Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul ha hx (norm_nonneg _) hM)) ((Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul he hy (norm_nonneg _) hd))).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

variable [DecidableEq κ]

/-- Section 13. The two endpoint maps may be rectangular. The list records
each occurrence of an internal matrix together with its rounded replacement. -/
theorem opRound_chain (A B : Matrix ι κ ℂ)
    (s : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) (X Y : Matrix κ μ ℂ)
    (M δ : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (ha : ‖A‖ ≤ M) (he : ‖A - B‖ ≤ δ)
    (hs : ∀ p ∈ s, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧ ‖p.1 - p.2‖ ≤ δ)
    (hy : ‖Y‖ ≤ M) (hx : ‖X - Y‖ ≤ δ) :
    ‖A * ((s.map Prod.fst).prod * X) - B * ((s.map Prod.snd).prod * Y)‖ ≤
      (s.length + 2 : ℝ) * M ^ (s.length + 1) * δ := by
  have aux : ‖(s.map Prod.snd).prod * Y‖ ≤ M ^ (s.length+1) ∧
      ‖(s.map Prod.fst).prod * X - (s.map Prod.snd).prod * Y‖ ≤
        (s.length + 1 : ℝ) * M ^ s.length * δ := by
    induction s with
    | nil => simpa using And.intro hy hx
    | cons p s ih =>
      obtain ⟨hp, hq, herr⟩ := hs p (by simp)
      obtain ⟨h1, h2⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      constructor
      · rw [pow_succ' M (s.length + 1)]
        exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hq h1 (norm_nonneg _) hM)
      · rw [show (s.length : ℝ) + 1 + 1 = s.length + 2 by ring]
        exact opRound_step _ _ _ _ M δ hM hd s.length hp herr h1 h2
  exact opRound_step _ _ _ _ M δ hM hd s.length ha he aux.1 aux.2

end Q484.Spectral
