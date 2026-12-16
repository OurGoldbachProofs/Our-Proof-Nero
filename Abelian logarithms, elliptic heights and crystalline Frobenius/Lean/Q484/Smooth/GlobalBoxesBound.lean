import Q484.Smooth.GlobalBoxes
import Q484.Smooth.GlobalProperBound
import Q484.Smooth.GlobalReorder
import Q484.Corners.JetPhase
import Q484.Smooth.GlobalCompose
import Q484.Smooth.GlobalJetLift
import Q484.Smooth.GlobalProperBlocks
import Q484.Corners.Physical

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 12500000

private theorem mul_entry_bound {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

variable {α β K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)

theorem fullJetLift_boxes_bound {k : ℕ} (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d) (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (m L : ℕ) {X : Type}
    (U : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) ℂ)
    (V : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) X ℂ)
    {b u v : ℝ} (hb : 0 ≤ b) (hM : ∀ t i j, ‖M t i j‖ ≤ b)
    (hD : ∀ t i j, ‖D t i j‖ ≤ b)
    (hU : ∀ i j, ‖U i j‖ ≤ u) (hV : ∀ i j, ‖V i j‖ ≤ v) :
    let full := fullSelectionIndices α (β × Fin d)
    let F := collapsedFull ↥(fullᶜ) (α → β)
    let I := α × β → JetIndex d J × G
    let Λ := Subtype P
    let n := L + F.card * (m-1)
    let C := Matrix.blockDiagonal (fun _ : Λ × I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1))))
    let R := Matrix.blockDiagonal (fun _ : Λ × I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1))))
    let f := (Equiv.refl (RetainedBox F m L)).prodCongr
      ((Equiv.refl Λ).prodCongr (jetBoxEquiv q hq e J))
    let left := (U * C).submatrix id f
    let right := (R * V).submatrix f id
    let dim := (Fintype.card (RetainedBox F m L × (Λ × I)) : ℝ)
    (∀ i j, ‖left i j‖ ≤ dim * (u * globalProperEntryBound α β d m L b)) ∧
    (∀ i j, ‖right i j‖ ≤ dim * (globalProperEntryBound α β d m L b * v)) := by
  intro full F I Λ n C R f left right dim
  obtain ⟨hc,hr⟩ := globalProper_blocks_bound β (Λ × I) M D m L hb hM hD
  exact ⟨fun i j => mul_entry_bound U C hU hc i (f j),
    fun i j => mul_entry_bound R V hr hV (f i) j⟩

end
end Q484.Smooth
