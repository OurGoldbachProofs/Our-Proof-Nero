import Q484.Compression.Columns

namespace Q484.Compression

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

noncomputable def inclusion (e : X ↪ Y) : Matrix Y X ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

theorem retract_inclusion (e : X ↪ Y) :
    (inclusion e).transpose * inclusion e = 1 := by
  ext x z
  simp [Matrix.mul_apply, inclusion, Matrix.one_apply, Function.swap, e.injective.eq_iff, eq_comm]

/-- Padded coordinates after the original change of basis. -/
theorem padded_retraction (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (h : U * V = 1) :
    (U * (inclusion e).transpose) * (inclusion e * V) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inclusion e).transpose, retract_inclusion,
    Matrix.one_mul, h]

theorem retained_column (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (h : V * U = 1) (B : Matrix Z Z ℂ) (x z : X) (c : ℂ)
    (hx : ∀ k, (B * U) k x = c * U k z) (y : Y) :
    ((inclusion e * V) * B * (U * (inclusion e).transpose)) y (e x) =
      if y = e z then c else 0 := by
  have step : ∀ j, (V * (B * U)) j x = c * (V * U) j z := by
    intro j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hx, mul_left_comm]
  rw [h] at step
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ B, Matrix.mul_assoc (inclusion e)]
  have right (A : Matrix Y X ℂ) :
      (A * (inclusion e).transpose) y (e x) = A y x := by
    simp [Matrix.mul_apply, inclusion, Function.swap, e.injective.eq_iff]
  rw [right, Matrix.mul_apply]
  rw [Finset.sum_eq_single z]
  · simp [step, Matrix.one_apply, inclusion]
  · intro j _ hj
    simp [step, Matrix.one_apply, hj]
  · simp

/-- Good columns need only be checked in the original coordinates. -/
theorem padded_permutation_rank (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (h : V * U = 1) (B : Matrix Z Z ℂ) (σ : Equiv.Perm Y) (c : ℂ)
    (bad : Finset Y)
    (good : ∀ j ∉ bad, ∃ x z, e x = j ∧ e z = σ j ∧ ∀ k, (B * U) k x = c * U k z) :
    ((inclusion e * V) * B * (U * (inclusion e).transpose) -
      Matrix.of (fun i j => if i = σ j then c else 0)).rank ≤ bad.card := by
  apply rank_sub_le_bad_card
  intro j hj y
  obtain ⟨x,z,rfl,hz,hx⟩ := good j hj
  rw [Matrix.of_apply, ← hz]
  exact retained_column e U V h B x z c hx y

end Q484.Compression
