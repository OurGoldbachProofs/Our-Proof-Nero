import Mathlib

namespace Q484.Readout

/-- Choose the generator with the prescribed complex argument for this embedding. -/
theorem shiftRoot {L Ω : Type*} [Field L] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (ι : L →+* Ω) (σ : Ω →+* ℂ) {N : ℕ} (hn : 0 < N)
    (hmu : ∀ x : Ω, x ^ N = 1 → ∃ y, ι y = x) :
    ∃ ζ : L, ζ ^ N = 1 ∧ (σ.comp ι) ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  have hs : IsPrimitiveRoot (σ a) N := ha.map_of_injective σ.injective
  obtain ⟨j, _, hj⟩ := hs.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp N hn.ne').pow_eq_one
  obtain ⟨ζ, hζ⟩ := hmu (a ^ j) (by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha.pow_eq_one, one_pow])
  refine ⟨ζ, ι.injective ?_, ?_⟩
  · rw [map_pow, hζ, ← pow_mul, Nat.mul_comm, pow_mul, ha.pow_eq_one, one_pow, map_one]
  · rw [RingHom.comp_apply, hζ, map_pow]
    exact hj

end Q484.Readout
