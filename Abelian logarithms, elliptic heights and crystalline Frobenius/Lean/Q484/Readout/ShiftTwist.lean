import Q484.Readout.ConjugatePhase

namespace Q484.Readout

theorem shiftTwist {L : Type} [Field L] {N : ℕ} [NeZero N]
    (τ₀ τ : L →+* ℂ) (ζ : L)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) (hζ : ζ ^ N = 1)
    (κ : (ZMod N)ˣ)
    (hτ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ (κ : ZMod N).val)
    (x : L) (a : ZMod N)
    (hx : τ₀ x = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / N)) :
    τ x = Complex.exp (2 * Real.pi * Complex.I * (((κ : ZMod N) * a).val : ℂ) / N) := by
  have he : x = ζ ^ a.val := by
    apply τ₀.injective
    rw [hx, map_pow, h₀, ← Complex.exp_nat_mul]
    congr 1
    ring
  have ht : τ ζ = τ₀ (ζ ^ (κ : ZMod N).val) := by
    rw [map_pow, h₀, hτ]
  rw [he, map_pow, ht, ← map_pow, root_phase_mul ζ hζ, map_pow, h₀, ← Complex.exp_nat_mul]
  congr 1
  ring

end Q484.Readout
