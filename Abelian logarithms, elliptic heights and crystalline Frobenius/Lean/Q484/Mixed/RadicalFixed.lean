import Mathlib

open scoped NumberField

namespace Q484.Mixed

private theorem power_difference_factor
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : R) (he : f x = f y) (n : ℕ) :
    ∃ b : R, x ^ n - y ^ n = (x - y) * b ∧
      f b * f y = (n : S) * f y ^ n := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, hf⟩ := ih
    refine ⟨b * x + y ^ n, ?_, ?_⟩
    · rw [pow_succ, pow_succ, mul_add, ← mul_assoc, ← hb]
      ring
    · rw [map_add, map_mul, map_pow, he, hf, Nat.cast_succ, pow_succ]
      ring

/-- Inertia fixes every integral radical whose order and value are units
at the chosen prime and whose power is fixed. -/
theorem inertia_fixes_radical
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] (w : Ideal (𝓞 F)) [w.IsMaximal] (σ : F ≃ₐ[K] F)
    (hin : ∀ x : 𝓞 F, σ • x - x ∈ w)
    (z : 𝓞 F) (N : ℕ) (hpos : 0 < N) (hN : (N : 𝓞 F) ∉ w)
    (hz : z ∉ w) (hpow : (σ • z) ^ N = z ^ N) : σ • z = z := by
  let f := Ideal.Quotient.mk w
  have he : f (σ • z) = f z := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hin z)
  have hz' : f z ≠ 0 := fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hN' : (N : (𝓞 F) ⧸ w) ≠ 0 := by
    rw [← map_natCast f]
    exact fun h => hN (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨b, hb, hf⟩ := power_difference_factor f (σ • z) z he N
  have hne : b ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hf
    exact mul_ne_zero hN' (pow_ne_zero N hz') hf.symm
  have hzero : (σ • z - z) * b = 0 := by rw [← hb, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)

end Q484.Mixed
