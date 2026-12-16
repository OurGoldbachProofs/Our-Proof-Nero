import Q484.Smooth.BlockFlatten
import Q484.Smooth.GlobalSubboxOrigin

namespace Q484.Smooth
open scoped Classical

variable {k N : ℕ} [NeZero N] {ι : Type*}

section
variable (W : Type*) [DecidableEq W] (b : (Fin k → Fin N) → Prop)

/-- Remove the common exceptional columns from a cyclic Fourier shift. -/
noncomputable def fourierMode (u : Fin k → ℤ) :
    Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ :=
  Matrix.of fun i j => if b j.2 then 0 else blockShiftLetter N W u i j

theorem fourierMode_bad (u : Fin k → ℤ) (i j : W × (Fin k → Fin N)) (hj : b j.2) :
    fourierMode W b u i j = 0 := by
  simp only [fourierMode, Matrix.of_apply, if_pos hj]

theorem fourierMode_apply (u : Fin k → ℤ) (i j : W × (Fin k → Fin N)) (hj : ¬ b j.2) :
    fourierMode W b u i j =
      if i = (j.1, shiftLetters N (-u) j.2) then 1 else 0 := by
  have h := blockShiftLetter_neg N W (-u)
  rw [neg_neg] at h
  simp only [fourierMode, Matrix.of_apply, if_neg hj, h, Matrix.submatrix_apply,
    Matrix.one_apply, Prod.map, id_eq]

theorem fourierMode_norm (u : Fin k → ℤ) (i j : W × (Fin k → Fin N)) :
    ‖fourierMode W b u i j‖ ≤ 1 := by
  by_cases hj : b j.2
  · rw [fourierMode_bad W b u i j hj]
    simp
  · rw [fourierMode_apply W b u i j hj]
    split <;> simp

theorem fourierMode_sum_norm (s : Finset ι) (c : ι → ℂ) (u : ι → Fin k → ℤ)
    (i j : W × (Fin k → Fin N)) :
    ‖(∑ a ∈ s, c a • fourierMode W b (u a)) i j‖ ≤ ∑ a ∈ s, ‖c a‖ := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (fourierMode_norm W b (u a) i j)

end

variable {α β : Type} {d J : ℕ} [DecidableEq (α × β → JetIndex d J)]
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (b : (Fin k → Fin N) → Prop)

theorem fourierMode_zero (u : Fin k → ℤ)
    (h : ∀ x, ¬ b x → ∀ r, (shiftLetters N (-u) x r).val / B = (x r).val / B)
    (i j : (α × β → JetIndex d J) × (Fin k → Fin N))
    (hne : subboxOrigin e B i ≠ subboxOrigin e B j) :
    fourierMode (α × β → JetIndex d J) b u i j = 0 := by
  by_cases hj : b j.2
  · exact fourierMode_bad _ b u i j hj
  rw [fourierMode_apply _ b u i j hj]
  refine if_neg fun he => hne ?_
  rw [he]
  exact subboxOrigin_eq e B _ _ rfl (h j.2 hj)

theorem fourierMode_sum_zero (s : Finset ι) (c : ι → ℂ) (u : ι → Fin k → ℤ)
    (h : ∀ a ∈ s, ∀ x, ¬ b x → ∀ r, (shiftLetters N (-(u a)) x r).val / B = (x r).val / B)
    (i j : (α × β → JetIndex d J) × (Fin k → Fin N))
    (hne : subboxOrigin e B i ≠ subboxOrigin e B j) :
    (∑ a ∈ s, c a • fourierMode (α × β → JetIndex d J) b (u a)) i j = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Matrix.smul_apply, fourierMode_zero e B b (u a) (h a ha) i j hne, smul_zero]

end Q484.Smooth
