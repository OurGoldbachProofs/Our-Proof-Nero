import Q484.Readout.ShiftForms
import Q484.Readout.ShiftInvertible

namespace Q484.Readout
open Matrix
noncomputable section

variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

def shiftBlock (j : Option (Fin n)) : Fin n ↪ Fin d where
  toFun k := h.symm (.inr (j,k))
  inj' := by
    intro a b hab
    exact congrArg Prod.snd (Sum.inr.inj (h.symm.injective hab))

def shiftBasisForm (w : Fin d) := periodForm period t (shiftBaseFreq h w)

def shiftBasisDelta (w : Fin d) :=
  periodDelta period t mark (shiftBaseFreq h w) (shiftBaseMark h w)

def shiftBasisMatrix :=
  shiftDirection (shiftBasisForm h period t) (shiftBasisDelta h period t mark)
    (h.symm (.inl ())) (shiftBlock h)

theorem shiftBasisMatrix_unit : IsUnit (shiftBasisMatrix h period t mark).det :=
  shiftDirection_isUnit h period t mark (shiftBasisForm h period t)
    (shiftBasisDelta h period t mark) _ (shiftBlock h) rfl (fun _ _ => rfl)
    (fun w => periodForm_per period t (shiftBaseFreq h w))
    (fun w => periodForm_mark period t mark (shiftBaseFreq h w) (shiftBaseMark h w))

theorem shiftBasis_per (b : Fin d → ℤ) :
    ∀ j y, shiftForms (shiftBasisForm h period t) b j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (shiftFreq (shiftBaseFreq h) b j k : ℂ) * y k :=
  shiftForms_per period t _ _ (fun w => periodForm_per period t (shiftBaseFreq h w)) b

theorem shiftBasis_mark (b : Fin d → ℤ) :
    shiftForms (shiftBasisForm h period t) b none (t mark) =
      2 * Real.pi * Complex.I * shiftMark (shiftBaseMark h) b +
        shiftDelta (shiftBasisDelta h period t mark) b :=
  shiftForms_mark t mark _ _ _
    (fun w => periodForm_mark period t mark (shiftBaseFreq h w) (shiftBaseMark h w)) b

end
end Q484.Readout
