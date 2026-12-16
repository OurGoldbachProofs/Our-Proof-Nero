import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalShiftJointRank
import Q484.Smooth.GlobalShiftJointError
import Q484.Smooth.GlobalShiftRepeat

namespace Q484.ExtensionsFull
open Q484.Smooth
open Q484.Compression Q484.Corners
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {R G K : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Field K] {d J s : ℕ} {B ε : ℝ}

theorem localize_lift (Λ A : Type) [Fintype Λ] [DecidableEq Λ] [Fintype A] [DecidableEq A]
    (τ : K →+* ℂ) (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ r i j, ‖(U r).map τ i j‖ ≤ B)
    (h : ∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ s ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ∃ L E : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        globalBlocks (fun _ : Λ => globalShiftJoint A Z) + L + E ∧
      L.rank ≤ Fintype.card Λ * (Fintype.card A * (Fintype.card R * s *
        Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1))) ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card R : ℝ) * ε * (B + ε)^(Fintype.card R - 1) := by
  intro X
  choose L E hU hL hE using h
  let V := fun r => (U r).map τ - E r
  have hr : ∀ r, (V r - Z r).rank ≤ s := by
    intro r
    unfold V
    rw [hU, show Z r + L r + E r - E r - Z r = L r by abel]
    exact hL r
  have hb : ∀ r i j, ‖V r i j‖ ≤ B + ε := by
    intro r i j
    exact (norm_sub_le _ _).trans (add_le_add (hz r i j) (hE r i j))
  have hu : ∀ r i j, ‖V r i j + E r i j‖ ≤ B + ε := by
    intro r i j
    simp only [V, Matrix.sub_apply, sub_add_cancel]
    exact (hz r i j).trans (le_add_of_nonneg_right hε)
  have he := globalShiftJointError A V E (add_nonneg hB hε) hε hb hu hE
  have eq : V + E = (fun r => (U r).map τ) := by
    funext r
    exact sub_add_cancel _ _
  rw [eq] at he
  have hm : (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
      globalBlocks (fun _ : Λ => globalShiftJoint A (fun r => (U r).map τ)) := by
    ext ⟨l,i⟩ ⟨k,j⟩ : 1
    by_cases hl : l = k
    · have h := congrArg (fun M => M i j) (globalShiftJointField_map A U τ)
      simpa [globalBlocks, Matrix.blockDiagonal_apply, hl] using h
    · simp [globalBlocks, Matrix.blockDiagonal_apply, hl]
  rw [hm]
  let W := globalBlocks (fun _ : Λ => globalShiftJoint A (fun r => (U r).map τ))
  let C := globalBlocks (fun _ : Λ => globalShiftJoint A V)
  let P := globalBlocks (fun _ : Λ => globalShiftJoint A Z)
  refine ⟨C - P, W - C, ?_, ?_, ?_⟩
  · change W = P + (C - P) + (W - C)
    abel
  · have h : C - P = (Matrix.blockDiagonal (fun _ : Λ => globalShiftJoint A V) -
        Matrix.blockDiagonal (fun _ : Λ => globalShiftJoint A Z)).submatrix Prod.swap Prod.swap := by
      rfl
    rw [h]
    refine (Matrix.rank_submatrix_le _ _ _).trans
      ((Compression.rank_blockDiagonal_sub_le _ _).trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun (_ : Λ) _ => globalShiftJoint_rank A V Z hr))
  · rintro ⟨l,i⟩ ⟨k,j⟩
    by_cases hl : l = k
    · simpa [W,C,globalBlocks,Matrix.blockDiagonal_apply,hl] using he i j
    · simp [W,C,globalBlocks,Matrix.blockDiagonal_apply,hl]
      positivity
end Q484.ExtensionsFull

