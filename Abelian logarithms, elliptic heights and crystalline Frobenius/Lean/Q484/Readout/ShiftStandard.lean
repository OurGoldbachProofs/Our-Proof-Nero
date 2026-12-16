import Q484.Readout.ShiftUnit

namespace Q484.Readout
variable {L : Type} [Field L] {N : ℕ} [NeZero N]

theorem shiftStandard (κ : ZMod N) :
    Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val = ZMod.stdAddChar κ := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem shiftStandardUnit (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) (τ : L →+* ℂ) :
    ∃ κ : (ZMod N)ˣ, τ ζ = ZMod.stdAddChar κ.val ∧
      τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val := by
  obtain ⟨κ, hκ⟩ := shiftUnit τ₀ ζ hζ h₀ τ
  exact ⟨κ, hκ.trans (shiftStandard κ.val), hκ⟩

end Q484.Readout
