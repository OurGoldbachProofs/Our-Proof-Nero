import Q484.Corners.ExactAtom
import Q484.Corners.Sign
import Q484.Corners.Matching

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
variable {α β γ L : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    {N n₀ : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N))
    (label : L ≃ ↥Λ) (eγ : (α → γ) ≃ Fin n₀)

local notation "S" => (allSelections α (β × γ))
set_option quotPrecheck false
local notation "P" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P (α → β))
local notation "E" => (collapsedEquiv P (α → β))

def signedAtom (h : (α → γ) → ℂ) (s : ℤ) (r : α × (β × γ) → ℤ)
    (x : Subtype (allowedLabels β Λ)) :=
  let p := (allowedLabelEquiv β Λ x).1
  let l := (allowedLabelEquiv β Λ x).2
  let δ := fun (a : ↥S) (j : ↥F) (i : Fin n₀) => fullDelta ℤ a (E j) (eγ.symm i)
  let c := fun a : ↥S => Complex.log (ZMod.stdAddChar (∑ q : P, properDelta (ZMod N) a q * p q))
  let A := gridLabelA F (fun _ t i => (label t).val (eγ.symm i))
  let B := gridLabelB F (fun _ i => h (eγ.symm i))
  let proper := fun a : ↥S => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
  (∑ a, ((s * productWeight r a : ℤ) : ℂ) • atomPhase F A B (δ a) (proper a) (c a))
    (fun j => label.symm (l (E j)))

theorem signedAtom_eq (h : (α → γ) → ℂ) (s : ℤ) (r : α × (β × γ) → ℤ)
    (x : Subtype (allowedLabels β Λ)) (n : ℕ) :
    let z := signedAtom Λ label eγ h s r x
    phaseCoupling n (fun j => Complex.exp z.1 * expWeight j) (phaseLinear z.2) =
      phaseCoupling n (fun j => ZMod.stdAddChar (∑ q : ↥S,
        (∏ i ∈ q.val, (r i : ZMod N)) * x.val q) ^ s * expWeight j * (s : ℂ)^j)
        (phase S (rowForm (expandMatrix (fullSelectionIndices α (β × γ))
          (fullDirectionMatrix β h))) (fun i => (r i : ℂ))) := by
  intro z
  let p := (allowedLabelEquiv β Λ x).1
  let l := (allowedLabelEquiv β Λ x).2
  let δ := fun (a : ↥S) (j : ↥F) (i : Fin n₀) => fullDelta ℤ a (E j) (eγ.symm i)
  let c := fun a : ↥S => Complex.log (ZMod.stdAddChar (∑ q : P, properDelta (ZMod N) a q * p q))
  let A := gridLabelA F (fun _ t i => (label t).val (eγ.symm i))
  let B := gridLabelB F (fun _ i => h (eγ.symm i))
  let proper := fun a : ↥S => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
  let u := fun a => atomPhase F A B (δ a) (proper a) (c a)
  let t := fun j : ↥F => label.symm (l (E j))
  have hx : joinAllowed β Λ p l = x.val :=
    congrArg Subtype.val ((allowedLabelEquiv β Λ).symm_apply_apply x)
  obtain ⟨ha,hb⟩ := exact_atom Λ p l label eγ r h
  refine (signed_phase s u (productWeight r) t n).trans ?_
  change Complex.exp (((∑ a, (productWeight r a : ℂ) • u a) t).1) = _ at ha
  change phaseLinear (((∑ a, (productWeight r a : ℂ) • u a) t).2) = _ at hb
  rw [ha, hb, hx]

end Q484.Corners


