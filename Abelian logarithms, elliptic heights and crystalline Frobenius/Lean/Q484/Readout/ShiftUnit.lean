import Mathlib

namespace Q484.Readout

theorem shiftUnit {L : Type*} [Field L] {N : ℕ} [NeZero N]
    (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (hτ₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) (τ : L →+* ℂ) :
    ∃ κ : (ZMod N)ˣ, τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val := by
  have hp := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hz : IsPrimitiveRoot ζ N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := τ₀) _ τ₀.injective
    rw [hτ₀]
    exact hp
  obtain ⟨m, hm, he⟩ := hp.eq_pow_of_pow_eq_one (show τ ζ ^ N = 1 by
    rw [← map_pow, hζ, map_one])
  have hc : m.Coprime N := by
    apply (hp.pow_iff_coprime (NeZero.pos N) m).mp
    rw [he]
    exact hz.map_of_injective τ.injective
  refine ⟨ZMod.unitOfCoprime m hc, ?_⟩
  change τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ (m : ZMod N).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]
  exact he.symm

end Q484.Readout
