import Q484.Smooth.GlobalProper
import Q484.Compression.RetainedBounds
import Q484.Corners.FusedBound

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def globalProperEntryBound (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    (d m L : ℕ) (B : ℝ) : ℝ :=
  let full := fullSelectionIndices α (β × Fin d)
  let F := collapsedFull ↥(fullᶜ) (α → β)
  (max 1 ((Fintype.card (↥(fullᶜ) ⊕ (α → β)) : ℝ) *
    ((d : ℝ) * B + 1)^Fintype.card α)) ^ (L + F.card * (m-1) - 1)

variable {α : Type} (β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)] {d : ℕ}

theorem globalProper_retained_bound (M : α → Matrix (Fin d) (Fin d) ℂ)
    (m L : ℕ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ t i j, ‖M t i j‖ ≤ B) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)
    ∀ x y, ‖retainedMatrix F m L
      (subEnd (globalProper (α → β) (fun t : α × β => M t.1))) x y‖ ≤
        globalProperEntryBound α β d m L B := by
  intro F x y
  exact retainedMatrix_subEnd_bound F m L
    (by positivity : 0 ≤ ((d : ℝ) * B + 1)^Fintype.card α)
    (globalProper_bound (α → β) (fun t : α × β => M t.1) hB (fun t => hM t.1)) x y

theorem globalProper_blocks_bound (I : Type) [Fintype I] [DecidableEq I]
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (m L : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hD : ∀ t i j, ‖D t i j‖ ≤ B) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)
    let C := Matrix.blockDiagonal (fun _ : I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1))))
    let R := Matrix.blockDiagonal (fun _ : I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1))))
    (∀ x y, ‖C x y‖ ≤ globalProperEntryBound α β d m L B) ∧
    (∀ x y, ‖R x y‖ ≤ globalProperEntryBound α β d m L B) := by
  intro F C R
  have hn : 0 ≤ globalProperEntryBound α β d m L B := by
    unfold globalProperEntryBound
    exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  constructor
  · exact fused_block_bound (fun _ : I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1))))
      _ hn (fun _ => globalProper_retained_bound β M m L hB hM)
  · exact fused_block_bound (fun _ : I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1))))
      _ hn (fun _ => globalProper_retained_bound β D m L hB hD)

end
end Q484.Smooth
