import Q484.Compression.ProductBounds
import Q484.Compression.KronBasis
import Q484.Smooth.GridSlice

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {H m N : ℕ} {Y : Fin m → Type*} {I : Type*}
  [Fintype I] [∀ j, Fintype (Y j)]

private theorem identity_tensor_entry {U V : Type*}
    {A : Matrix U V ℂ} {a : ℝ} (ha : ∀ u v, ‖A u v‖ ≤ a)
    (u : Fin H × U) (v : Fin H × V) :
    ‖((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ A) u v‖ ≤ a := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]
    exact ha _ _
  · rw [zero_mul, norm_zero]
    exact (norm_nonneg _).trans (ha u.2 v.2)

/-- A common multiplicity index contributes an identity matrix, hence no
additional loss in the entry bound. The ambient row order is arbitrary. -/
theorem distinguishedProduct_explicit (e : I ≃ Fin H × (∀ j, Y j))
    (L : ∀ j, Matrix (Y j) (Fin N) ℂ) (R : ∀ j, Matrix (Fin N) (Y j) ℂ)
    (h : ∀ j, R j * L j = 1) {B : Fin m → ℝ}
    (hl : ∀ j y x, ‖L j y x‖ ≤ B j) (hr : ∀ j x y, ‖R j x y‖ ≤ B j) :
    let l := ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix L).submatrix e id
    let r := ((1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix R).submatrix id e
    r * l = 1 ∧ (∀ i x, ‖l i x‖ ≤ ∏ j, B j) ∧ (∀ x i, ‖r x i‖ ≤ ∏ j, B j) := by
  intro l r
  let A := (1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix L
  let D := (1 : Matrix (Fin H) (Fin H) ℂ) ⊗ₖ piMatrix R
  have ht : piMatrix R * piMatrix L = 1 := by
    rw [piMatrix_mul]
    simp only [h, piMatrix_one]
  have hd : D * A = 1 :=
    kron_retraction (1 : Matrix (Fin H) (Fin H) ℂ) 1 (piMatrix L) (piMatrix R)
      (Matrix.one_mul _) ht
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [l, r]
    ext x y
    calc
      _ = (D * A) x y := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact e.sum_comp (fun z => D x z * A z y)
      _ = _ := by rw [hd]
  · exact fun i x => identity_tensor_entry (piMatrix_norm_le hl) (e i) x
  · exact fun x i => identity_tensor_entry (piMatrix_norm_le hr) x (e i)

theorem distinguishedProduct (e : I ≃ Fin H × (∀ j, Y j))
    (L : ∀ j, Matrix (Y j) (Fin N) ℂ) (R : ∀ j, Matrix (Fin N) (Y j) ℂ)
    (h : ∀ j, R j * L j = 1) {B : Fin m → ℝ}
    (hl : ∀ j y x, ‖L j y x‖ ≤ B j) (hr : ∀ j x y, ‖R j x y‖ ≤ B j) :
    ∃ l : Matrix I (testGrid H m N) ℂ, ∃ r : Matrix (testGrid H m N) I ℂ,
      r * l = 1 ∧ (∀ i x, ‖l i x‖ ≤ ∏ j, B j) ∧ (∀ x i, ‖r x i‖ ≤ ∏ j, B j) := by
  exact ⟨_, _, distinguishedProduct_explicit e L R h hl hr⟩

theorem distinguishedProduct_uniform (e : I ≃ Fin H × (∀ j, Y j))
    (L : ∀ j, Matrix (Y j) (Fin N) ℂ) (R : ∀ j, Matrix (Fin N) (Y j) ℂ)
    (h : ∀ j, R j * L j = 1) {B : ℝ}
    (hl : ∀ j y x, ‖L j y x‖ ≤ B) (hr : ∀ j x y, ‖R j x y‖ ≤ B) :
    ∃ l : Matrix I (testGrid H m N) ℂ, ∃ r : Matrix (testGrid H m N) I ℂ,
      r * l = 1 ∧ (∀ i x, ‖l i x‖ ≤ B ^ m) ∧ (∀ x i, ‖r x i‖ ≤ B ^ m) := by
  simpa using distinguishedProduct e L R h (B := fun _ => B) hl hr

end Q484.Compression

