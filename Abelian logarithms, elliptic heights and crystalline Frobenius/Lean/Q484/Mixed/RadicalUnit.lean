import Mathlib

namespace Q484.Mixed
open NumberField Polynomial

/-- A single denominator clears every positive radical order. -/
theorem radical_unit {K F : Type} [Field K] [Field F] [NumberField K]
    [NumberField F] [Algebra K F] (c b : 𝓞 K) (y : F) (N : ℕ)
    (hN : 0 < N) (hy : y ^ N = algebraMap K F ((b : K) / (c : K))) (hc : c ≠ 0) :
    ∃ z : 𝓞 F, (z : F) = algebraMap K F (c : K) * y ∧
      z ^ N = algebraMap (𝓞 K) (𝓞 F) (c ^ (N-1) * b) := by
  have hcK : (c : K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  have hp : (algebraMap K F (c : K) * y) ^ N =
      algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) (c ^ (N-1) * b)) := by
    rw [mul_pow, hy, ← map_pow, ← map_mul,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
      IsScalarTower.algebraMap_apply (𝓞 K) K F, map_mul (algebraMap (𝓞 K) K),
      map_pow]
    apply congrArg (algebraMap K F)
    change (c : K) ^ N * ((b : K) / (c : K)) = (c : K) ^ (N-1) * (b : K)
    rw [← mul_div_assoc, div_eq_iff hcK]
    calc
      _ = (c : K) ^ (N-1+1) * (b : K) := by rw [Nat.sub_add_cancel hN]
      _ = _ := by rw [pow_succ]; ring
  have hi : IsIntegral (𝓞 F) (algebraMap K F (c : K) * y) := by
    refine ⟨X ^ N - C (algebraMap (𝓞 K) (𝓞 F) (c ^ (N-1) * b)),
      monic_X_pow_sub_C _ hN.ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hp, sub_self]
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff.mp hi)
  refine ⟨z, hz, ?_⟩
  apply IsFractionRing.injective (𝓞 F) F
  rw [map_pow, hz, hp]

end Q484.Mixed
