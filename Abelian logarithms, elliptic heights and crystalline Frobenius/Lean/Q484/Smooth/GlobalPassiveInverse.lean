import Q484.Smooth.GlobalPassive
import Q484.Smooth.GlobalBlocksBounds

namespace Q484.Smooth
noncomputable section

variable {Q X F W I P : Type} {H : ℕ}
    (reg : W × I ≃ F) (row : (Q × X) × P ≃ Fin H)
    (idx : I × ((Q × W) × P) ≃ Fin H) [DecidableEq Q] [DecidableEq P]

def globalCoreRow : Fin H ≃ X × (Q × P) where
  toFun i := ((row.symm i).1.2,(row.symm i).1.1,(row.symm i).2)
  invFun j := row ((j.2.1,j.1),j.2.2)
  left_inv i := by simp
  right_inv j := by simp

def globalCoreCol : Fin H ≃ F × (Q × P) where
  toFun j := (reg ((idx.symm j).2.1.2,(idx.symm j).1),(idx.symm j).2.1.1,(idx.symm j).2.2)
  invFun i := idx ((reg.symm i.1).2,(i.2.1,(reg.symm i.1).1),i.2.2)
  left_inv i := by simp
  right_inv j := by simp

theorem globalCoreBlocks (M : Matrix X F ℂ) :
    globalPassiveCore reg row idx M =
      (Matrix.blockDiagonal (fun _ : Q × P => M)).submatrix
        (globalCoreRow row) (globalCoreCol reg idx) := by
  ext i j : 1
  simp [globalPassiveCore, globalCoreRow, globalCoreCol, Matrix.blockDiagonal_apply]

theorem globalCore_inverse [Fintype Q] [Fintype P] [Fintype F] [DecidableEq X]
    (M : Matrix X F ℂ) (D : Matrix F X ℂ) (h : M * D = 1) :
    globalPassiveCore reg row idx M * (globalPassiveCore reg row idx D.transpose).transpose = 1 ∧
    (globalPassiveCore reg row idx D.transpose).transpose * globalPassiveCore reg row idx M = 1 := by
  have ht : (globalPassiveCore reg row idx D.transpose).transpose =
      (Matrix.blockDiagonal (fun _ : Q × P => D)).submatrix
        (globalCoreCol reg idx) (globalCoreRow row) := by
    rw [globalCoreBlocks]
    ext i j : 1
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    simp only [eq_comm]
  have hc : globalPassiveCore reg row idx M *
      (globalPassiveCore reg row idx D.transpose).transpose = 1 := by
    rw [ht,globalCoreBlocks, ← Spectral.gaugeSubmatrixMul, ← Matrix.blockDiagonal_mul]
    ext i j : 1
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply,h,Matrix.one_apply]
    by_cases h₁ : (globalCoreRow row i).2 = (globalCoreRow row j).2
    · have he : (globalCoreRow row i).1 = (globalCoreRow row j).1 ↔ i = j :=
        ⟨fun h₂ => (globalCoreRow row).injective (Prod.ext h₂ h₁),fun h₂ => by rw [h₂]⟩
      simp [h₁,he]
    · have hn : i ≠ j := fun h₂ => h₁ (by rw [h₂])
      simp [h₁,hn]
  exact ⟨hc,mul_eq_one_comm.mp hc⟩

end
end Q484.Smooth
