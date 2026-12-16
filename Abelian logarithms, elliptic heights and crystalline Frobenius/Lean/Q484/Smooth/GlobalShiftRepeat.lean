import Q484.Smooth.GlobalBlocks

namespace Q484.Smooth
variable {K X : Type} [Field K] [Fintype X]

theorem globalShift_repeat (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (τ : K →+* ℂ) (U : Matrix X X K) (Z V : Matrix X X ℂ)
    {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : (U.map τ - V).rank ≤ s) (he : ∀ i j, ‖(V - Z) i j‖ ≤ ε) :
    ∃ L E : Matrix (Λ × X) (Λ × X) ℂ,
      (globalBlocks (fun _ : Λ => U)).map τ = globalBlocks (fun _ : Λ => Z) + L + E ∧
      L.rank ≤ Fintype.card Λ * s ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  let W := (globalBlocks (fun _ : Λ => U)).map τ
  let B := globalBlocks (fun _ : Λ => V)
  let A := globalBlocks (fun _ : Λ => Z)
  refine ⟨W - B, B - A, ?_, ?_, ?_⟩
  · change W = A + (W - B) + (B - A)
    abel
  · have eq : W - B = (Matrix.blockDiagonal (fun _ : Λ => U.map τ) -
        Matrix.blockDiagonal (fun _ : Λ => V)).submatrix Prod.swap Prod.swap := by
      ext ⟨l,i⟩ ⟨k,j⟩ : 1
      by_cases hl : l = k <;> simp [W, B, globalBlocks, Matrix.blockDiagonal_apply, hl]
    rw [eq]
    refine (Matrix.rank_submatrix_le _ _ _).trans
      ((Compression.rank_blockDiagonal_sub_le _ _).trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun (_ : Λ) _ => hr))
  · rintro ⟨l,i⟩ ⟨k,j⟩
    by_cases hl : l = k
    · simpa [A, B, globalBlocks, Matrix.blockDiagonal_apply, hl] using he i j
    · simp [A, B, globalBlocks, Matrix.blockDiagonal_apply, hl, hε]

end Q484.Smooth
