import Q484.Smooth.GlobalRelabelFull
import Q484.Smooth.GlobalRelabelInverse

namespace Q484.Smooth
open Q484.Compression Q484.Corners
noncomputable section
variable {α : Type} (β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N : ℕ} [NeZero N] (Λ : Set ((α → Fin d) → ZMod N))
    (κ : (ZMod N)ˣ) (g D : Matrix (Fin d) (Fin d) (ZMod N)) (hD : D * g = 1)

include hD in
theorem globalRelabel_allowed (l : ↥(allSelections α (β × Fin d)) → ZMod N) :
    allowedLabels β (globalFullLabel κ g '' Λ) (globalRelabel κ g l) ↔
      allowedLabels β Λ l := by
  unfold allowedLabels
  apply forall_congr'
  intro f
  have he : (fun t => globalRelabel κ g l (fullPair f t).val) =
      globalFullLabel κ g (fun t => l (fullPair f t).val) := by
    funext t
    exact globalRelabel_full κ g l f t
  rw [he]
  constructor
  · rintro ⟨x,hx,h⟩
    rw [← globalFullLabel_injective (α := α) κ g D hD h]
    exact hx
  · exact fun h => ⟨_,h,rfl⟩

def globalLabelEquiv : Subtype (allowedLabels β Λ) ≃
    Subtype (allowedLabels β (globalFullLabel κ g '' Λ)) :=
  (Equiv.ofBijective _ (globalRelabel_bijective (α := α) (β := β) κ g D hD)).subtypeEquiv
    (fun l => (globalRelabel_allowed β Λ κ g D hD l).symm)

theorem globalLabelEquiv_val (l : Subtype (allowedLabels β Λ)) :
    (globalLabelEquiv β Λ κ g D hD l).val = globalRelabel κ g l.val := rfl
end
end Q484.Smooth
