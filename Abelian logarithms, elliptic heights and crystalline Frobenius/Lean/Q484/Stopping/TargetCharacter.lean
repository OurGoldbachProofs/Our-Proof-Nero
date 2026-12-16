import Q484.Readout.ShiftBasis

namespace Q484.Stopping
open Q484.Readout Matrix

theorem target_character {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : V) (z : Fin d → ℂ) (w : Fin d) :
    ((shiftBasisMatrix h period t mark)ᵀ *ᵥ z) w =
      characterDirection (shiftBasisForm h period t w) (shiftBasisDelta h period t mark w)
        (h.symm (.inl ())) (fun a => shiftBlock h a) z :=
  characterDirection_sum
    (characterDirection (shiftBasisForm h period t w) (shiftBasisDelta h period t mark w)
      (h.symm (.inl ())) (fun a => shiftBlock h a)) z

end Q484.Stopping
