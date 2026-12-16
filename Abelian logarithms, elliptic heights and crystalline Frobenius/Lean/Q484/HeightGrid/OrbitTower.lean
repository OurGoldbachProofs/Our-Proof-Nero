import Q484.Division.Ramification

namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Division

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

theorem orbit_root_power (F : Type) [Field F] [NumberField F] :
    rootDiscr F ^ Module.finrank ℚ F = ((discr F).natAbs : ℝ) := by
  have hp : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  change (|(discr F : ℝ)| ^ (1 / (Module.finrank ℚ F : ℝ))) ^ Module.finrank ℚ F = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ hp,
    Real.rpow_one]
  rw [Nat.cast_natAbs, Int.cast_abs]

set_option maxHeartbeats 1800000 in
theorem orbit_root_of_span (n : ℕ) (hn : 0 < n)
    (h : differentIdeal (𝓞 K) (𝓞 L) ∣ Ideal.span {(n : 𝓞 L)}) :
    rootDiscr L ≤ rootDiscr K * n := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  have hnorm := Nat.le_of_dvd (pow_pos hn _) hd
  have ht := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hnat : (discr L).natAbs ≤ (discr K).natAbs ^ Module.finrank K L * n ^ Module.finrank ℚ L := by
    rw [ht, mul_comm]
    exact Nat.mul_le_mul_left _ hnorm
  have hpow : rootDiscr K ^ Module.finrank ℚ L =
      ((discr K).natAbs : ℝ) ^ Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, pow_mul, orbit_root_power]
  apply le_of_pow_le_pow_left₀ (Module.finrank_pos (R := ℚ) (M := L)).ne'
    (mul_nonneg (rootDiscr_nonneg K) (Nat.cast_nonneg n))
  rw [orbit_root_power, mul_pow, hpow]
  exact_mod_cast hnat

theorem orbit_fw_of_span (T : Finset ℕ)
    (h : IsGalois K L → (∀ p ∈ T, Nat.Prime p) → unramifiedOutside K L T →
      differentIdeal (𝓞 K) (𝓞 L) ∣
        Ideal.span {((Module.finrank K L * ∏ p ∈ T, p : ℕ) : 𝓞 L)}) :
    fwDifferentBound K L T := by
  intro hgal hp hu
  have hn := Nat.mul_pos (Module.finrank_pos (R := K) (M := L))
    (Finset.prod_pos (fun p hmem => (hp p hmem).pos))
  simpa only [Nat.cast_mul, mul_assoc] using orbit_root_of_span K L _ hn (h hgal hp hu)

end Q484.Height
