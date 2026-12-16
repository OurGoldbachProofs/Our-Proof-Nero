import Mathlib.NumberTheory.Padics.RingHoms

namespace Q484.Katz

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem elevenIntegralAvoids (z : ℤ_[11]) :
    7 + 11 * z ≠ 0 ∧ 7 + 11 * z ≠ 1728 := by
  have h : PadicInt.toZMod (7 + 11 * z) = 7 := by
    rw [map_add, map_mul, map_ofNat, map_ofNat,
      show (11 : ZMod 11) = 0 by decide, zero_mul, add_zero]
  constructor
  · intro he
    rw [he, map_zero] at h
    exact (by decide : (0 : ZMod 11) ≠ 7) h
  · intro he
    rw [he, map_ofNat] at h
    exact (by decide : (1728 : ZMod 11) ≠ 7) h

theorem elevenAvoids (z : ℤ_[11]) :
    7 + 11 * (z : ℚ_[11]) ≠ 0 ∧ 7 + 11 * (z : ℚ_[11]) ≠ 1728 := by
  have hinj : Function.Injective (algebraMap ℤ_[11] ℚ_[11]) :=
    fun _ _ h => PadicInt.ext h
  have h := elevenIntegralAvoids z
  simpa only [map_add, map_mul, map_ofNat, map_zero, PadicInt.algebraMap_apply]
    using And.intro (hinj.ne h.1) (hinj.ne h.2)

theorem elevenAvoidsMap (K : Type*) [Field K] [Algebra ℚ_[11] K] (z : ℤ_[11]) :
    algebraMap ℚ_[11] K (7 + 11 * (z : ℚ_[11])) ≠ 0 ∧
    algebraMap ℚ_[11] K (7 + 11 * (z : ℚ_[11])) ≠ 1728 := by
  have h := elevenAvoids z
  have hinj := (algebraMap ℚ_[11] K).injective
  simpa only [map_zero, map_ofNat] using And.intro (hinj.ne h.1) (hinj.ne h.2)

end Q484.Katz
