import Q484.AddChange.LetterIdeal
import Q484.Division.IntegralNorm

namespace Q484.Local
open NumberField Q484.Smooth Q484.AddChange

theorem letterClearingValue {F : Type} [Field F] [NumberField F]
    {L : Type*} [NormedField L] [CharZero L] [IsUltrametricDist L]
    (σ : F →+* L) {I : Ideal (𝓞 F)} {r : 𝓞 F} {z : F} {bits D a b₀ J : ℕ}
    (hr : r ∈ I) (hne : r ≠ 0) (hb : 0 < b₀)
    (hz : IdealClears (letterIdeal I bits D a b₀ J) z) :
    ‖σ z‖ ≤ (‖σ (algebraMap (𝓞 F) F r)‖^D *
      ((‖σ (algebraMap (𝓞 F) F r)‖^a * ‖(b₀ : L)‖)^J * ‖(J.factorial : L)‖) *
      ‖(2 : L)‖^bits)⁻¹ := by
  have hm : (↑((2 : ℕ)^bits) : 𝓞 F) * (r^D * (r^a * (b₀ : 𝓞 F))^J *
      (J.factorial : 𝓞 F)) ∈ letterIdeal I bits D a b₀ J :=
    Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
      (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hr D)
        (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.pow_mem_pow hr a)
          (Ideal.subset_span (Set.mem_singleton _))) J))
        (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨b, he⟩ := hz _ hm
  have hi := Q484.Division.integral_norm_le_one σ b
  rw [← he] at hi
  simp only [map_mul, map_natCast, map_pow, Nat.cast_pow, Nat.cast_ofNat,
    map_ofNat, norm_mul, norm_pow] at hi
  have hn : algebraMap (𝓞 F) F r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hne
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn)
  have hq := norm_pos_iff.mpr (Nat.cast_ne_zero (R := L) |>.mpr hb.ne')
  have hf := norm_pos_iff.mpr (Nat.cast_ne_zero (R := L) |>.mpr (Nat.factorial_pos J).ne')
  have ht : 0 < ‖(2 : L)‖ := norm_pos_iff.mpr two_ne_zero
  rw [← one_div, le_div_iff₀ (by positivity)]
  convert hi using 1
  ring

end Q484.Local

