import Q484.Compression.TaylorBounds
import Q484.Compression.DirectionLabel
import Q484.Compression.ModeProduct

namespace Q484.Compression
open scoped Kronecker

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]
  {N : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]

theorem grid_zero_matrix (m : ℕ) (z : (ι → ℤ) →+ ℂ) :
    truncatedProductMatrix (m := m)
      (fun t k => 1 * gridLabel H 0 t * z 0 ^ k.val / (k.val.factorial : ℂ)) = 1 := by
  ext p q
  have hz : gridLabel H 0 p.1 = 1 := (gridLabelCharacter H p.1).map_zero_eq_one
  rw [truncatedProductMatrix_entry, Matrix.one_apply]
  by_cases he : p = q
  · subst q
    simp [hz]
  · rw [ite_eq_right he]
    split
    · rename_i h
      have hne : p.2.val - q.2.val ≠ 0 := by
        intro hzero
        exact he (Prod.ext h.1 (Fin.ext (le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) h.2)))
      simp [zero_pow hne]
    · rfl

theorem grid_zero_mode (n : ι → ℕ) [∀ i, NeZero (n i)] (a : AddChar (faceBox n) ℂ) :
    1 * a (-(signedFaceShift n 0)) = 1 := by
  have h : signedFaceShift n 0 = 0 := by
    funext i
    simp [signedFaceShift]
  simp [h]

theorem grid_passive [Fintype J] [DecidableEq J] {P : Type*} [Fintype P]
    (m : ℕ) (z : J → ((ι → ℤ) →+ ℂ)) (Q : Matrix P P ℂ) :
    let B := fun j => truncatedProductMatrix (m := m)
      (fun t k => 1 * gridLabel H 0 t * z j 0 ^ k.val / (k.val.factorial : ℂ))
    (((1 : Matrix (J → H × Fin m) (J → H × Fin m) ℂ) ⊗ₖ Q) -
      piMatrix B ⊗ₖ Q).rank = 0 := by
  intro B
  have h : B = fun _ : J => (1 : Matrix (H × Fin m) (H × Fin m) ℂ) :=
    funext fun j => grid_zero_matrix H m (z j)
  rw [h,piMatrix_one,sub_self,Matrix.rank_zero]

end Q484.Compression
