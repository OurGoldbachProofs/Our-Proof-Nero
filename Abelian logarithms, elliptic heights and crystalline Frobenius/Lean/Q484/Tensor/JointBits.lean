import Mathlib

namespace Q484.Tensor

theorem jointBits {F K : Type*} [Field F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] (σ : F →+* K)
    (hnorm : ‖σ (p : F)‖ = (p : ℝ)⁻¹) {bits : ℕ} {m : ℝ} (hm : (bits : ℝ) ≤ m) :
    (‖σ (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^m := by
  have h : ‖σ (2 : F)‖⁻¹ ≤ 2 := by
    by_cases he : p = 2
    · subst p
      simpa using (congrArg (fun z : ℝ => z⁻¹) hnorm).le
    have hp2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm he)
    have hcop : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd))
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hbez : (a : K) * p + (b : K) * 2 = 1 := by exact_mod_cast hab
    rw [map_natCast] at hnorm
    have hs : ‖(p : K)‖ < 1 := by
      rw [hnorm]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have htwo : 1 ≤ ‖(2 : K)‖ := by
      by_contra! hlt
      have small (z : ℤ) (x : K) (hx : ‖x‖ < 1) : ‖(z : K) * x‖ < 1 := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x)
          (IsUltrametricDist.norm_intCast_le_one K z)) hx
      have lt := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt (small a _ hs) (small b _ hlt))
      rw [hbez, norm_one] at lt
      exact lt_irrefl _ lt
    rw [map_ofNat]
    exact (inv_le_one_of_one_le₀ htwo).trans (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) h bits).trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)

end Q484.Tensor
