import Q484.Smooth.ChainError
import Q484.Compression.Model

namespace Q484.Compression

open Q484.Smooth

variable {L X : Type*} [Fintype X] [DecidableEq X]
    (U V : L → Matrix X X ℂ) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h : ∀ l i j, entryApprox B δ (U l i j) (V l i j))

include hB hδ h

theorem rounded_word_error (w : List L) (i j : X) :
    ‖(w.map U).prod i j - (w.map V).prod i j‖ ≤
      (Fintype.card X : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  have letters : List.Forall₂ (fun A D : Matrix X X ℂ =>
      ∀ a b, entryApprox B δ (A a b) (D a b)) (w.map U) (w.map V) := by
    induction w with
    | nil => exact .nil
    | cons l w ih => exact .cons (h l) ih
  have endpoint (a b : X) :
      entryApprox B δ ((1 : Matrix X X ℂ) a b) ((1 : Matrix X X ℂ) a b) := by
    by_cases hab : a = b
    · simp [entryApprox, Matrix.one_apply, hab, hB, hδ]
    · simp [entryApprox, Matrix.one_apply, hab, le_trans zero_le_one hB, hδ]
  simpa only [Matrix.mul_one, List.length_map] using
    (roundedChain _ _ 1 1 B δ letters endpoint i j).2.2

/-- The same correction is retained on both sides and contributes zero error. -/
theorem rounded_station_error (terms : List (ℂ × List L)) (C : Matrix X X ℂ) (i j : X) :
    ‖(station U terms + C) i j - (station V terms + C) i j‖ ≤
      (terms.map fun t => ‖t.1‖ * ((Fintype.card X : ℝ)^t.2.length *
        (t.2.length + 1 : ℕ) * B^t.2.length * δ)).sum := by
  rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_right_eq_sub]
  unfold station
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_sub_add_comm, ← mul_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (rounded_word_error U V B δ hB hδ h t.2 i j)
      (norm_nonneg _)

end Q484.Compression
