import Q484.Compression.BoxAlphabet
import Q484.Corners.Matching
import Q484.Corners.Reorder

noncomputable section
namespace Q484.Corners
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def boxRegister (P : Type) [DecidableEq P] {W I : Type}
    (mat : Matrix (W × I) (W × I) ℂ) : Matrix ((P × W) × I) ((P × W) × I) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then mat (i.1.2,i.2) (j.1.2,j.2) else 0

private theorem boxRegister_pair {F P Y W I : Type} [DecidableEq F] [DecidableEq P]
    [DecidableEq Y] (T : Type) [DecidableEq T] (a : Y ≃ F × P)
    (mat : Matrix (W × I) (W × I) ℂ) (t s : T) (x y : Y) (w z : W) (i j : I) :
    (if (t,(a x).1) = (s,(a y).1) then
      boxRegister P mat (((a x).2,w),i) (((a y).2,z),j) else 0) =
    registerShift T (registerShift Y mat) (t,x,w,i) (s,y,z,j) := by
  by_cases ht : t = s
  · by_cases hx : x = y
    · simp [registerShift, boxRegister, ht, hx]
    · have h : (a x).1 = (a y).1 → (a x).2 ≠ (a y).2 :=
        fun h₁ h₂ => hx (a.injective (Prod.ext h₁ h₂))
      by_cases h₁ : (a x).1 = (a y).1
      · simp [registerShift, boxRegister, ht, hx, h₁, h h₁]
      · simp [registerShift, boxRegister, ht, hx, h₁]
  · simp [registerShift, ht]

theorem boxReorder {α γ L W S : Type} {N k : ℕ} [NeZero N]
    (T β : Type) [DecidableEq T] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq L]
    (Λ : Set ((α → γ) → ZMod N)) (label : L ≃ ↥Λ)
    (mat : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ)
    (B : S → (Fin k → Fin N) → Matrix
      ((T × (↥(collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) → L)) ×
        (↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W)
      ((T × (↥(collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) → L)) ×
        (↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) ℂ) :
    let e := reorderEquiv T (Fin k → Fin N) (matchingEquiv β Λ label W)
    (boxAlphabet N B (.inl (boxRegister (↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
      mat))).submatrix e e =
      registerShift T (registerShift (Subtype (allowedLabels β Λ)) mat) := by
  intro e
  let a := (allowedLabelEquiv β Λ).trans (Equiv.prodComm _ _)
  let b := Equiv.arrowCongr
    (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)).symm label.symm
  let p := a.trans (Equiv.prodCongr b (Equiv.refl _))
  ext ⟨t,x,w,i⟩ ⟨s,y,z,j⟩
  exact boxRegister_pair T p mat t s x y w z i j

end Q484.Corners
