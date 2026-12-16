import Q484.Compression.CollapseCorner
import Q484.Compression.ProductBounds

namespace Q484.Compression

variable {P F U : Type*} [Fintype F] [DecidableEq U]

theorem cornerCollapse_norm_le {A : Matrix P P ℂ} {B : Matrix P F ℂ} {H : Matrix F U ℂ}
    {a b h : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b)
    (hh : ∀ i j, ‖H i j‖ ≤ h) (i j : P ⊕ U) :
    ‖cornerCollapse A B H i j‖ ≤ max 1 (max a ((Fintype.card F : ℝ) * b * h)) := by
  cases i with
  | inl p =>
    cases j with
    | inl q => exact le_max_of_le_right (le_max_of_le_left (ha p q))
    | inr u =>
      apply le_max_of_le_right
      apply le_max_of_le_right
      rw [mul_assoc]
      exact productEntry_norm_le hb hh p u
  | inr u =>
    apply le_max_of_le_left
    cases j with
    | inl p => simp [cornerCollapse]
    | inr v =>
      by_cases hv : u = v
      · subst v
        simp [cornerCollapse]
      · simp [cornerCollapse,hv]

end Q484.Compression
