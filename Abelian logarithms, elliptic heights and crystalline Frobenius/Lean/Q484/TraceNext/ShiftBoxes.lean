import Q484.Smooth.GlobalShiftBoxes
import Q484.Smooth.GlobalProperRank
import Q484.Corners.JetBoxes

namespace Q484.TraceNext
open Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {α β G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Fintype G] [DecidableEq G] {d N J k : ℕ} [NeZero N]

/-- The proper Taylor substitution commutes with the shift, for arbitrary
left matrices in the common jet coordinates. -/
theorem shiftBoxes (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d)
    (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ) (m L : ℕ)
    {X : Type}
    (U : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) ℂ)
    (V : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) X ℂ)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β))ᶜ).card)
    (mat : Matrix ((α × β → JetIndex d J) × (Fin k → Fin N))
      ((α × β → JetIndex d J) × (Fin k → Fin N)) ℂ) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)
    let T := RetainedBox F m L
    let Y := Subtype P
    let I := α × β → JetIndex d J × G
    let C := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1)))
    let R := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1)))
    let g := jetBoxEquiv q hq e J
    let f := (Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr g)
    let left := (U * Matrix.blockDiagonal (fun _ : Y × I => C)).submatrix id f
    let right := (Matrix.blockDiagonal (fun _ : Y × I => R) * V).submatrix f id
    U * registerShift T (registerShift Y (mat.submatrix g.symm g.symm)) * V =
      left * registerShift T (registerShift Y mat) * right := by
  intro F T Y I C R g f left right
  have hCR : C * R = 1 :=
    (globalProper_rank M D hDM h (0 : α × β → Fin d → ℂ) 0 0 m L hd).1
  exact (globalShiftBoxes g U V C R hCR mat).symm

end Q484.TraceNext
