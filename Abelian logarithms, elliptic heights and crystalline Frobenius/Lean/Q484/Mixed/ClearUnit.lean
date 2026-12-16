import Mathlib

namespace Q484.Mixed
open NumberField

/-- The absolute norm of the product of numerator and denominator
ideals clears both a nonzero element and its inverse. -/
theorem clearUnit {K : Type*} [Field K] [NumberField K] (a : Kˣ) :
    ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ ((M : K) * (a : K)) ∧
      IsIntegral ℤ ((M : K) * (a : K)⁻¹) := by
  obtain ⟨b, c, _, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hb : algebraMap (𝓞 K) K b ≠ 0 := by
    intro hz
    rw [hz, zero_div] at h
    exact a.ne_zero h.symm
  have hc : algebraMap (𝓞 K) K c ≠ 0 := by
    intro hz
    rw [hz, div_zero] at h
    exact a.ne_zero h.symm
  let I : Ideal (𝓞 K) := Ideal.span {b * c}
  have hI : I ≠ ⊥ := by
    intro he
    have hz : b * c = 0 := Ideal.span_singleton_eq_bot.mp he
    exact mul_ne_zero hb hc (by rw [← map_mul, hz, map_zero])
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
    (show (I.absNorm : 𝓞 K) ∈ Ideal.span {b * c} from Ideal.absNorm_mem I)
  have hm := congrArg (algebraMap (𝓞 K) K) hd
  rw [map_natCast, map_mul, map_mul] at hm
  refine ⟨I.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI), ?_, ?_⟩
  · have he : (I.absNorm : K) * (a : K) = algebraMap (𝓞 K) K (b * b * d) := by
      rw [hm, ← h, map_mul, map_mul]
      field_simp
    rw [he]
    exact RingOfIntegers.isIntegral_coe _
  · have he : (I.absNorm : K) * (a : K)⁻¹ = algebraMap (𝓞 K) K (c * c * d) := by
      rw [hm, ← h, inv_div, map_mul, map_mul]
      field_simp
    rw [he]
    exact RingOfIntegers.isIntegral_coe _

end Q484.Mixed
