import Mathlib

namespace Q484.Compression

private theorem mul_entry_bound {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

variable {X Y : Type*} [Fintype X] (i : Matrix Y X ℂ) (A : Matrix X X ℂ)
    (p : Matrix X Y ℂ) (D : Matrix Y Y ℂ) {a b c d : ℝ}
    (hi : ∀ r s, ‖i r s‖ ≤ a) (hA : ∀ r s, ‖A r s‖ ≤ b)
    (hp : ∀ r s, ‖p r s‖ ≤ c)

include hi hA hp

theorem padded_entry_bound (r s : Y) :
    ‖(i * A * p) r s‖ ≤ (Fintype.card X : ℝ)^2 * a * b * c := by
  refine (mul_entry_bound _ p (mul_entry_bound i A hi hA) hp r s).trans_eq ?_
  ring

theorem correction_entry_bound (hD : ∀ r s, ‖D r s‖ ≤ d) (r s : Y) :
    ‖(i * A * p - D) r s‖ ≤ (Fintype.card X : ℝ)^2 * a * b * c + d := by
  rw [Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (padded_entry_bound i A p hi hA hp r s) (hD r s))

theorem corrected_entry_bound (R : Matrix Y Y ℂ) {e : ℝ}
    (hD : ∀ r s, ‖D r s‖ ≤ d) (hR : ∀ r s, ‖R r s‖ ≤ e) (r s : Y) :
    ‖(R + (i * A * p - D)) r s‖ ≤ e + ((Fintype.card X : ℝ)^2 * a * b * c + d) := by
  rw [Matrix.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hR r s)
    (correction_entry_bound i A p D hi hA hp hD r s))

/-- Cancellation leaves just the rounding error above the padded entry bound. -/
theorem corrected_entry_of_error (R : Matrix Y Y ℂ) {ε : ℝ}
    (herr : ∀ r s, ‖D r s - R r s‖ ≤ ε) (r s : Y) :
    ‖(R + (i * A * p - D)) r s‖ ≤ (Fintype.card X : ℝ)^2 * a * b * c + ε := by
  rw [Matrix.add_apply, Matrix.sub_apply, show R r s + ((i * A * p) r s - D r s) =
    (i * A * p) r s - (D r s - R r s) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (padded_entry_bound i A p hi hA hp r s) (herr r s))

end Q484.Compression
