import Q484.Smooth.GlobalBlocks
import Q484.Smooth.Ideal

namespace Q484.Smooth

variable {X Y I K R : Type*} (Λ : Type*) [DecidableEq Λ]

private theorem globalBlocks_retract {P Q S T : Type*} [Fintype Λ]
    [Fintype Q] [Fintype T] [DecidableEq P] [DecidableEq S]
    (C : Matrix P Q ℂ) (D : Matrix Q P ℂ) (h : C * D = 1)
    (e : S ≃ P × Λ) (f : T ≃ Q × Λ) :
    (Matrix.blockDiagonal (fun _ : Λ => C)).submatrix e f *
      (Matrix.blockDiagonal (fun _ : Λ => D)).submatrix f e = 1 := by
  rw [← Spectral.gaugeSubmatrixMul e f e, ← Matrix.blockDiagonal_mul]
  ext i j : 1
  simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, h, Matrix.one_apply]
  by_cases ha : (e i).2 = (e j).2
  · have he : (e i).1 = (e j).1 ↔ i = j :=
      ⟨fun h₁ => e.injective (Prod.ext h₁ ha), fun h₁ => by rw [h₁]⟩
    simp [ha, he]
  · have hn : i ≠ j := fun h₁ => ha (by rw [h₁])
    simp [ha, hn]

theorem globalBlocks_inverse [Fintype Λ] [Fintype X] [Fintype Y] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    (C : Matrix X (Y × I) ℂ) (D : Matrix (Y × I) X ℂ)
    (hcd : C * D = 1) (hdc : D * C = 1) :
    globalBlocksC Λ C * globalBlocksD Λ D = 1 ∧
    globalBlocksD Λ D * globalBlocksC Λ C = 1 :=
  ⟨globalBlocks_retract Λ C D hcd (Equiv.prodComm Λ X) (globalBlocksIndex Λ Y I),
   globalBlocks_retract Λ D C hdc (globalBlocksIndex Λ Y I) (Equiv.prodComm Λ X)⟩

theorem globalBlocks_bounds (C : Matrix X (Y × I) ℂ) (D : Matrix (Y × I) X ℂ)
    {b c : ℝ} (hc : ∀ i j, ‖C i j‖ ≤ b) (hd : ∀ i j, ‖D i j‖ ≤ c) :
    (∀ i j, ‖globalBlocksC Λ C i j‖ ≤ b) ∧ (∀ i j, ‖globalBlocksD Λ D i j‖ ≤ c) := by
  constructor
  · rintro ⟨l,x⟩ ⟨y,k,i⟩
    have h := hc x (y,i)
    by_cases he : l = k
    · simpa [globalBlocksC, globalBlocksIndex, Matrix.blockDiagonal_apply, he] using h
    · simpa [globalBlocksC, globalBlocksIndex, Matrix.blockDiagonal_apply, he] using
        (norm_nonneg _).trans h
  · rintro ⟨y,k,i⟩ ⟨l,x⟩
    have h := hd (y,i) x
    by_cases he : k = l
    · simpa [globalBlocksD, globalBlocksIndex, Matrix.blockDiagonal_apply, he] using h
    · simpa [globalBlocksD, globalBlocksIndex, Matrix.blockDiagonal_apply, he] using
        (norm_nonneg _).trans h

theorem globalBlocks_den [CommRing R] [Field K] [Algebra R K]
    {J : Ideal R} (A : Λ → Matrix X X K)
    (h : ∀ l i j, IdealClears J (A l i j)) :
    ∀ i j, IdealClears J (globalBlocks A i j) := by
  rintro ⟨l,x⟩ ⟨k,y⟩
  by_cases he : l = k
  · subst k
    simpa [globalBlocks, Matrix.blockDiagonal_apply] using h l x y
  · simp only [globalBlocks, Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply,
      if_neg he]
    exact fun _ _ => ⟨0, by simp⟩

end Q484.Smooth
