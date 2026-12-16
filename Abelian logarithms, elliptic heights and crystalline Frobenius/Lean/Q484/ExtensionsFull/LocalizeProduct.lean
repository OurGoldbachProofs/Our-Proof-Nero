import Q484.Smooth.FourierActual
namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Spectral Matrix
open scoped Kronecker Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

theorem localized_product {R G Λ Λ₀ I : Type} [Fintype R] [DecidableEq R] [Fintype G]
    [DecidableEq G] [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    [Fintype I] {d J : ℕ} (p : Λ₀ ≃ Λ) (T : Type) [Fintype T] [DecidableEq T]
    (L U B : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (h : ∀ r, L r * U r = U r * B r) (g : I ≃ (R → JetIndex d J × G)) :
    let f := p.prodCongr (Equiv.refl ((T × (R → G)) × (R → JetIndex d J)))
    let V := (globalBlocksC Λ (multiJointC T U)).submatrix f id
    let e := (Equiv.refl T).prodCongr ((Equiv.refl Λ).prodCongr g)
    globalBlocks (fun _ : Λ₀ => globalShiftJoint T L) * V.submatrix id e =
      V.submatrix id e * registerShift T (registerShift Λ ((jointMatrix B).submatrix g g)) := by
  intro f V e
  have he : globalBlocks (fun _ : Λ₀ => globalShiftJoint T L) =
      (globalBlocks (fun _ : Λ => globalShiftJoint T L)).submatrix f f := by
    ext ⟨l,u⟩ ⟨j,v⟩ : 1
    simp [f,globalBlocks,Matrix.blockDiagonal_apply]
  let t := globalBlocksIndex Λ T (R → JetIndex d J × G)
  let A := (1 : Matrix T T ℂ) ⊗ₖ jointMatrix B
  have ha : multiJointC T (fun r => U r * B r) = multiJointC T U * A := by
    unfold multiJointC A jointMatrix
    have h₀ := gaugeSubmatrixMul (multiJointRows T R G d J) (Equiv.refl _) id ((1 : Matrix T T ℂ) ⊗ₖ piMatrix U) ((1 : Matrix T T ℂ) ⊗ₖ piMatrix B)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, piMatrix_mul] at h₀
    exact h₀
  have hb : registerShift T (registerShift Λ ((jointMatrix B).submatrix g g)) =
      (Matrix.blockDiagonal (fun _ : Λ => A)).submatrix (e.trans t) (e.trans t) := by
    ext ⟨a,b,x⟩ ⟨c,d',y⟩ : 1
    by_cases h₁ : a = c <;> by_cases h₂ : b = d' <;>
      simp [e,t,globalBlocksIndex,registerShift,A,Matrix.blockDiagonal_apply,Matrix.one_apply,h₁,h₂]
  rw [he,hb]
  change _ * (globalBlocksC Λ (multiJointC T U)).submatrix f e =
    (globalBlocksC Λ (multiJointC T U)).submatrix f e * _
  rw [← gaugeSubmatrixMul f f e, globalShiftProduct]
  simp only [h, ha]
  unfold globalBlocksC
  rw [Matrix.blockDiagonal_mul (fun _ : Λ => multiJointC T U) (fun _ => A)]
  simp only [Matrix.submatrix_submatrix]
  exact gaugeSubmatrixMul _ (e.trans t) _ _ _

end Q484.ExtensionsFull

