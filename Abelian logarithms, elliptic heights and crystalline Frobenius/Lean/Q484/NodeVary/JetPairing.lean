import Q484.Readout.ShiftFixedBoth

namespace Q484.NodeVary
open Q484.Smooth Q484.FourierCut Q484.Main Q484.Stopping Q484.Readout
open scoped Fin.CommRing

theorem jetPairing (n : ℕ) {N : ℕ} [NeZero N] {L : Type} [Field L]
    (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (b : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) (x : X),
        τ₀ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq (fun j => (b j : ZMod N)) x : L) =
          Complex.exp (2 * Real.pi * Complex.I *
            (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) b)
              (shiftFreq (shiftBaseFreq (flattenShift n)) b) x.toAdd).val / N)) := by
  obtain ⟨χ,hi,hm,hp,_⟩ := shiftFixed_flatten_both
    (AddMonoidHom.id (Fin n → ZMod N)) (fun _ _ h => h) (fun t _ => ⟨t,rfl⟩)
    0 (fun _ : (ZMod N)ˣ => by simp) τ₀ ζ hζ h₀
  exact ⟨χ,hi,hm,hp⟩

end Q484.NodeVary
#print axioms Q484.NodeVary.jetPairing
