import Q484.Compression.ProductMatrix
import Q484.Compression.ColumnBounds

namespace Q484.Compression

variable {J E : Type*} [Fintype J] {X Y : J → Type*}

theorem piMatrix_norm_le {M : ∀ j, Matrix (Y j) (X j) ℂ} {R : J → ℝ}
    (h : ∀ j y x, ‖M j y x‖ ≤ R j) (y : ∀ j, Y j) (x : ∀ j, X j) :
    ‖piMatrix M y x‖ ≤ ∏ j, R j := by
  rw [piMatrix_apply, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h j (y j) (x j))

theorem productEntry_norm_le {U V W : Type*} [Fintype V]
    {A : Matrix U V ℂ} {B : Matrix V W ℂ} {a b : ℝ}
    (ha : ∀ u v, ‖A u v‖ ≤ a) (hb : ∀ v w, ‖B v w‖ ≤ b) (u : U) (w : W) :
    ‖(A * B) u w‖ ≤ (Fintype.card V : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v : V, a * b := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_mul]
      exact mul_le_mul (ha u v) (hb v w) (norm_nonneg _) ((norm_nonneg _).trans (ha u v))
    _ = _ := by simp

variable [DecidableEq J] [∀ j, Fintype (X j)]

/-- The two ends in product_chain each sum over the original dimensions once. -/
theorem product_endpoint_bounds
    {i : ∀ j, Matrix (Y j) (X j) ℂ} {p : ∀ j, Matrix (X j) (Y j) ℂ}
    {out : Matrix E (∀ j, X j) ℂ} {input : Matrix (∀ j, X j) E ℂ}
    {I P : J → ℝ} {A B : ℝ}
    (hi : ∀ j y x, ‖i j y x‖ ≤ I j) (hp : ∀ j x y, ‖p j x y‖ ≤ P j)
    (ho : ∀ e x, ‖out e x‖ ≤ A) (hu : ∀ x e, ‖input x e‖ ≤ B) :
    (∀ e y, ‖(out * piMatrix p) e y‖ ≤
      (∏ j, (Fintype.card (X j) : ℝ)) * (A * ∏ j, P j)) ∧
    (∀ y e, ‖(piMatrix i * input) y e‖ ≤
      (∏ j, (Fintype.card (X j) : ℝ)) * ((∏ j, I j) * B)) := by
  constructor
  · intro e y
    simpa only [Fintype.card_pi, Nat.cast_prod] using
      productEntry_norm_le ho (piMatrix_norm_le hp) e y
  · intro y e
    simpa only [Fintype.card_pi, Nat.cast_prod] using
      productEntry_norm_le (piMatrix_norm_le hi) hu y e

/-- Recovering original endpoints from compressed ones costs the padded dimensions. -/
theorem product_endpoint_reverse_bounds [∀ j, Fintype (Y j)] [∀ j, DecidableEq (X j)]
    {i : ∀ j, Matrix (Y j) (X j) ℂ} {p : ∀ j, Matrix (X j) (Y j) ℂ}
    {out : Matrix E (∀ j, X j) ℂ} {input : Matrix (∀ j, X j) E ℂ}
    {I P : J → ℝ} {A B : ℝ} (h : ∀ j, p j * i j = 1)
    (hi : ∀ j y x, ‖i j y x‖ ≤ I j) (hp : ∀ j x y, ‖p j x y‖ ≤ P j)
    (ho : ∀ e y, ‖(out * piMatrix p) e y‖ ≤ A)
    (hu : ∀ y e, ‖(piMatrix i * input) y e‖ ≤ B) :
    (∀ e x, ‖out e x‖ ≤ (∏ j, (Fintype.card (Y j) : ℝ)) * (A * ∏ j, I j)) ∧
    (∀ x e, ‖input x e‖ ≤ (∏ j, (Fintype.card (Y j) : ℝ)) * ((∏ j, P j) * B)) := by
  have he : piMatrix p * piMatrix i = 1 := by
    rw [piMatrix_mul]
    simp only [h, piMatrix_one]
  obtain ⟨a,b⟩ := product_endpoint_bounds hp hi ho hu
  rw [Matrix.mul_assoc, he, Matrix.mul_one] at a
  rw [← Matrix.mul_assoc, he, Matrix.one_mul] at b
  exact ⟨a,b⟩

end Q484.Compression
