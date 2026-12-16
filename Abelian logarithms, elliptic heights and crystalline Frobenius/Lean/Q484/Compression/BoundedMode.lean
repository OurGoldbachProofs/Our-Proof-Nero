import Q484.Compression.ModeCost

namespace Q484.Compression
open scoped Kronecker

private theorem passive_entry {Y X P : Type*} [DecidableEq P]
    (i : Matrix Y X ℂ) {b : ℝ} (hi : ∀ x y, ‖i x y‖ ≤ b)
    (x : Y × P) (y : X × P) :
    ‖(i ⊗ₖ (1 : Matrix P P ℂ)) x y‖ ≤ b := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [mul_one]
    exact hi _ _
  · rw [mul_zero, norm_zero]
    exact (norm_nonneg _).trans (hi x.1 y.1)

private theorem boundedModeMul {A B C : Type*} [Fintype B]
    (U : Matrix A B ℂ) (V : Matrix B C ℂ) (r s : ℝ)
    (hu : ∀ i j, ‖U i j‖ ≤ r) (hv : ∀ i j, ‖V i j‖ ≤ s) (i : A) (j : C) :
    ‖(U * V) i j‖ ≤ Fintype.card B * (r * s) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : B, r * s := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hu i k) (hv k j) (norm_nonneg _) ((norm_nonneg _).trans (hu i k))
    _ = _ := by simp
variable {X Y A I T : Type*} (E : I × A ≃ Y) (i : Matrix Y X ℂ)
    (p : Matrix X Y ℂ) (P : Type*) [DecidableEq P] {b c : ℝ}

theorem modeLift_entry (hi : ∀ x y, ‖i x y‖ ≤ b) (x : (P × A) × I) (y : X × P) :
    ‖modeLift E i P x y‖ ≤ b :=
  passive_entry i hi (E (x.2,x.1.2),x.1.1) y

theorem modeReturn_entry (hp : ∀ x y, ‖p x y‖ ≤ b) (x : X × P) (y : (P × A) × I) :
    ‖modeReturn E p P x y‖ ≤ b :=
  passive_entry p hp x (E (y.2,y.1.2),y.1.1)

variable [Fintype X] [Fintype P]

theorem modeLift_input_entry (input : Matrix (X × P) T ℂ)
    (hi : ∀ x y, ‖i x y‖ ≤ b) (hin : ∀ x y, ‖input x y‖ ≤ c)
    (x : (P × A) × I) (y : T) :
    ‖(modeLift E i P * input) x y‖ ≤ Fintype.card (X × P) * (b * c) :=
  boundedModeMul _ _ _ _ (modeLift_entry E i P hi) hin x y

theorem output_modeReturn_entry (output : Matrix T (X × P) ℂ)
    (hout : ∀ x y, ‖output x y‖ ≤ c) (hp : ∀ x y, ‖p x y‖ ≤ b)
    (x : T) (y : (P × A) × I) :
    ‖(output * modeReturn E p P) x y‖ ≤ Fintype.card (X × P) * (c * b) :=
  boundedModeMul _ _ _ _ hout (modeReturn_entry E p P hp) x y

end Q484.Compression
