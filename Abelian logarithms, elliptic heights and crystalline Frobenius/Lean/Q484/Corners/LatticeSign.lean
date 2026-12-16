import Q484.Criterion.LatticeAtom
import Q484.Corners.SignedAtom

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Readout Q484.Criterion Matrix
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ L D₀ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
  {N w : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N)) (label : L ≃ ↥Λ)
  (A : Matrix (α → γ) (Fin w) ℤ) (D : Matrix (Fin w) (α → γ) ℤ)
  (cosetLabel : L → D₀) (res : D₀ → (α → γ) → ZMod N)

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))

def latticeSymbol (V : Fin w → ℂ) (s : ℤ) (r : α × (β × γ) → ℤ)
    (x : Subtype (allowedLabels β Λ)) :=
  let p := (allowedLabelEquiv β Λ x).1
  let l := (allowedLabelEquiv β Λ x).2
  let δ := fun (a : ↥S₁) (j : ↥F₁) => Aᵀ *ᵥ fullDelta ℤ a (E₁ j)
  let c := fun (a : ↥S₁) (d : ↥F₁ → D₀) => Complex.log (ZMod.stdAddChar
    ((∑ q : P₁, properDelta (ZMod N) a q * p q) +
      ∑ j : ↥F₁, ∑ g, fullDelta (ZMod N) a (E₁ j) g * res (d j) g))
  let t := fun j : ↥F₁ => label.symm (l (E₁ j))
  let a₀ := gridLabelA F₁ (fun _ t => ColumnMap N D (label t).val)
  let b₀ := gridLabelB F₁ (fun _ => V)
  let proper := fun a : ↥S₁ => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
  (∑ a, ((s * productWeight r a : ℤ) : ℂ) •
    atomPhase F₁ a₀ b₀ (δ a) (proper a) (c a (cosetLabel ∘ t))) t

theorem latticeSymbol_eq
    (hres : ∀ t, (label t).val - ColumnMap N A (ColumnMap N D (label t).val) = res (cosetLabel t))
    (V : Fin w → ℂ) (s : ℤ) (r : α × (β × γ) → ℤ)
    (x : Subtype (allowedLabels β Λ)) (n : ℕ) :
    let h := fun g => ∑ i, (A g i : ℂ) * V i
    let z := latticeSymbol Λ label A D cosetLabel res V s r x
    phaseCoupling n (fun j => Complex.exp z.1 * expWeight j) (phaseLinear z.2) =
      phaseCoupling n (fun j => ZMod.stdAddChar (∑ q : ↥S₁,
        (∏ i ∈ q.val, (r i : ZMod N)) * x.val q) ^ s * expWeight j * (s : ℂ)^j)
        (phase S₁ (rowForm (expandMatrix (fullSelectionIndices α (β × γ))
          (fullDirectionMatrix β h))) (fun i => (r i : ℂ))) := by
  intro h z
  let p := (allowedLabelEquiv β Λ x).1
  let l := (allowedLabelEquiv β Λ x).2
  let δ := fun (a : ↥S₁) (j : ↥F₁) => Aᵀ *ᵥ fullDelta ℤ a (E₁ j)
  let c := fun (a : ↥S₁) (d : ↥F₁ → D₀) => Complex.log (ZMod.stdAddChar
    ((∑ q : P₁, properDelta (ZMod N) a q * p q) +
      ∑ j : ↥F₁, ∑ g, fullDelta (ZMod N) a (E₁ j) g * res (d j) g))
  let t := fun j : ↥F₁ => label.symm (l (E₁ j))
  let a₀ := gridLabelA F₁ (fun _ t => ColumnMap N D (label t).val)
  let b₀ := gridLabelB F₁ (fun _ => V)
  let proper := fun a : ↥S₁ => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
  let u := fun a => atomPhase F₁ a₀ b₀ (δ a) (proper a) (c a (cosetLabel ∘ t))
  have hx : joinAllowed β Λ p l = x.val :=
    congrArg Subtype.val ((allowedLabelEquiv β Λ).symm_apply_apply x)
  obtain ⟨ha,hb⟩ := latticeAtom Λ p l label A D cosetLabel res hres r V
  refine (signed_phase s u (productWeight r) t n).trans ?_
  change Complex.exp (((∑ a, (productWeight r a : ℂ) • u a) t).1) = _ at ha
  change phaseLinear (((∑ a, (productWeight r a : ℂ) • u a) t).2) = _ at hb
  rw [ha, hb, hx]

end Q484.Corners
