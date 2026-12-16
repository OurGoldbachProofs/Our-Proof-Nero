import Q484.Compression.JetBlock
import Q484.Spectral.ReindexGauge

namespace Q484.Smooth

variable {Λ X Y I K : Type*} [DecidableEq Λ] [DecidableEq I] [Field K]

noncomputable def globalBlocks (A : Λ → Matrix X X K) : Matrix (Λ × X) (Λ × X) K :=
  (Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap

def globalBlocksIndex (Λ Y I : Type*) : Y × (Λ × I) ≃ (Y × I) × Λ where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def globalBlocksC (Λ : Type*) [DecidableEq Λ] (C : Matrix X (Y × I) ℂ) :
    Matrix (Λ × X) (Y × (Λ × I)) ℂ :=
  (Matrix.blockDiagonal (fun _ : Λ => C)).submatrix Prod.swap (globalBlocksIndex Λ Y I)

noncomputable def globalBlocksD (Λ : Type*) [DecidableEq Λ] (D : Matrix (Y × I) X ℂ) :
    Matrix (Y × (Λ × I)) (Λ × X) ℂ :=
  (Matrix.blockDiagonal (fun _ : Λ => D)).submatrix (globalBlocksIndex Λ Y I) Prod.swap

theorem globalBlocks_inner (B : Λ × I → Matrix Y Y ℂ) :
    (Matrix.blockDiagonal (fun l => Matrix.blockDiagonal (fun i => B (l,i)))).submatrix
      (globalBlocksIndex Λ Y I) (globalBlocksIndex Λ Y I) = Matrix.blockDiagonal B := by
  ext ⟨x,l,i⟩ ⟨y,k,j⟩ : 1
  by_cases hl : l = k <;> by_cases hi : i = j <;>
    simp [Matrix.blockDiagonal_apply, globalBlocksIndex, hl, hi]

variable [Fintype Λ] [Fintype X] [Fintype Y] [Fintype I]

theorem globalBlocks_rank (τ : K →+* ℂ) (A : Λ → Matrix X X K)
    (B : Λ × I → Matrix Y Y ℂ) (C : Matrix X (Y × I) ℂ) (D : Matrix (Y × I) X ℂ)
    {r : ℕ} (h : ∀ l, ((A l).map τ - C * Matrix.blockDiagonal (fun i => B (l,i)) * D).rank ≤ r) :
    ((globalBlocks A).map τ - globalBlocksC Λ C * Matrix.blockDiagonal B *
      globalBlocksD Λ D).rank ≤ Fintype.card Λ * r := by
  let T := fun l => C * Matrix.blockDiagonal (fun i => B (l,i)) * D
  have ht : (Matrix.blockDiagonal T).submatrix Prod.swap Prod.swap =
      globalBlocksC Λ C * Matrix.blockDiagonal B * globalBlocksD Λ D := by
    unfold T
    rw [Matrix.blockDiagonal_mul (fun l => C * Matrix.blockDiagonal (fun i => B (l,i))) (fun _ => D),
      Matrix.blockDiagonal_mul (fun _ => C) (fun l => Matrix.blockDiagonal (fun i => B (l,i))),
      Spectral.gaugeSubmatrixMul Prod.swap (globalBlocksIndex Λ Y I) Prod.swap,
      Spectral.gaugeSubmatrixMul Prod.swap (globalBlocksIndex Λ Y I) (globalBlocksIndex Λ Y I),
      globalBlocks_inner B]
    all_goals rfl
  have he : (globalBlocks A).map τ - globalBlocksC Λ C * Matrix.blockDiagonal B *
      globalBlocksD Λ D =
      (Matrix.blockDiagonal (fun l => (A l).map τ) - Matrix.blockDiagonal T).submatrix
        Prod.swap Prod.swap := by
    rw [← ht]
    ext ⟨l,x⟩ ⟨k,y⟩ : 1
    by_cases hl : l = k <;> simp [globalBlocks, Matrix.blockDiagonal_apply, hl]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans
    ((Compression.rank_blockDiagonal_sub_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun l _ => h l))

end Q484.Smooth

