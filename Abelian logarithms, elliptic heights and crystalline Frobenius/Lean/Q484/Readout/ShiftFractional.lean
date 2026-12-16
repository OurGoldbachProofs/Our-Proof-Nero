import Mathlib

namespace Q484.Readout
open scoped NumberField

/-- Clearing the denominator of one inverse coefficient suffices for
the whole module of shifts. -/
theorem shift_isFractional {F J : Type*} [Field F] [NumberField F]
    (q : ℕ) (T : J → F) (hT : ∃ j, T j ≠ 0) (s : Submodule (𝓞 F) F)
    (hs : ∀ z ∈ s, ∀ j, ∃ y : 𝓞 F, z * T j = 2 ^ q * algebraMap (𝓞 F) F y) :
    IsFractional (nonZeroDivisors (𝓞 F)) s := by
  obtain ⟨j, hj⟩ := hT
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) (T j)⁻¹
  have hb' : algebraMap (𝓞 F) F b ≠ 0 := by
    intro he
    rw [he, div_zero] at hab
    exact inv_ne_zero hj hab.symm
  have ha := (div_eq_iff hb').mp hab
  refine ⟨b, hb, ?_⟩
  intro z hz
  obtain ⟨y, hy⟩ := hs z hz j
  refine ⟨a * (2 ^ q * y), ?_⟩
  rw [map_mul, map_mul, map_pow, map_ofNat, ← hy, ha, Algebra.smul_def]
  calc
    _ = (T j)⁻¹ * T j * (algebraMap (𝓞 F) F b * z) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hj, one_mul]

end Q484.Readout
